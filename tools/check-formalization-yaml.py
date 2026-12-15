#!/usr/bin/env python3
"""Check `formalization.yaml` against its schema and against the repository.

    python3 tools/check-formalization-yaml.py          # the schema and the static checks
    python3 tools/check-formalization-yaml.py --lean   # also resolve every declaration in Lean

`formalization.yaml` (https://github.com/mathlib-initiative/formalization.yaml) is the project's
self-report. Every claim in it that the repository can confirm is checked here, so that it cannot
drift from the code unnoticed:

* the file validates against the v0.4 JSON schema, vendored in `tools/formalization-yaml/`
  (upstream commit 99c678e, 2026-08-26), by a small validator for exactly the keywords that
  schema uses — a vendored schema using any other keyword is refused rather than half-checked;
* `project.license` is what `LICENSE` says;
* `status.sorry_count` is the number of `sorry` terms in the Lean sources (comments and strings
  excluded, `comparator/Challenge.lean` excluded, as the standard asks), and
  `status.sorry_in_definitions` does not exceed it;
* every `status.main_results` entry names a declaration declared in its `file`; when it names a
  Comparator configuration, that configuration lists its `comparator_theorem`, whose proof in
  `comparator/Solution.lean` is an application of the declaration, and permits every axiom the
  entry claims; conversely every theorem of such a configuration is some entry's
  `comparator_theorem`;
* `status.axioms` contains the axioms of every main result;
* every declaration under `alignment` is declared in one of its `module`s, and every name in the
  Lean column of the book's statement map (the two tables of Appendix A) is under `alignment`;
* `comparator/Challenge.lean`, which restates the definitions its statements use, does so by an
  exact copy of `FiniteFreeCurves/Vocabulary.lean`: the same import lines, all from Mathlib, and
  between its `BEGIN` and `END` lines that module's text from `@[expose] public section` on.
  Comparator accepts the challenge only if each definition is the same declaration as the
  library's, term for term, and only the same text in the same module context guarantees that
  (`comparator/README.md`); `lake comparator` takes minutes, this check a millisecond.

With `--lean` every declaration named anywhere in the file is also resolved by Lean itself
(`lake env lean` on a generated file importing the five libraries, so it needs an up-to-date
`lake build`): it must exist and live in the stated file, a main result must use exactly the
axioms it claims, and `status.axioms` must contain the axioms of every declaration named.
Without `--lean` the "declared in" checks read the sources, tracking `namespace`, `section` and
`end`, which is exact for the declarations this project writes by hand.

Exit status 0 when everything passes, 1 otherwise; each failure is printed on its own line.
"""

import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
YAML_FILE = ROOT / "formalization.yaml"
SCHEMA_FILE = ROOT / "tools" / "formalization-yaml" / "v0.4.schema.json"
# The book's statement map (Appendix A): the paper's statements, then the literature's.
STATEMENT_MAP = [ROOT / "papers" / "chapter-A" / "section-1" / "subsection-1.tex",
                 ROOT / "papers" / "chapter-A" / "section-2" / "subsection-1.tex"]
SOLUTION = ROOT / "comparator" / "Solution.lean"
CHALLENGE = ROOT / "comparator" / "Challenge.lean"
VOCABULARY = ROOT / "FiniteFreeCurves" / "Vocabulary.lean"
# The lines around the copy of the vocabulary in the challenge, matched at the start of a line.
COPY_BEGIN, COPY_END, COPY_FROM = "-- BEGIN:", "-- END", "@[expose] public section"
IMPORT = re.compile(r"(?:(?:public|private|meta)\s+)*import\s+(\S+)")
# `sorry` there is the challenge, not an open proof obligation.
SORRY_EXEMPT = {"comparator/Challenge.lean"}
LIBRARIES = ["FiniteFreeCurves", "HeltonVinnikov", "Walsh", "Fujie", "ToMathlib"]
# The phrases a `LICENSE` file must contain for each `project.license` this script knows.
LICENSE_TEXT = {"Apache-2.0": ["Apache License", "Version 2.0, January 2004"]}

failures = []


def fail(message):
    failures.append(message)


# --- the schema ------------------------------------------------------------------------------

KEYWORDS = {"$schema", "$id", "$comment", "title", "description", "type", "required",
            "properties", "items", "minLength", "minItems", "minimum", "enum", "const", "allOf",
            "if", "then", "not"}
TYPES = {
    "object": lambda x: isinstance(x, dict),
    "array": lambda x: isinstance(x, list),
    "string": lambda x: isinstance(x, str),
    "integer": lambda x: isinstance(x, int) and not isinstance(x, bool),
    "number": lambda x: isinstance(x, (int, float)) and not isinstance(x, bool),
    "boolean": lambda x: isinstance(x, bool),
    "null": lambda x: x is None,
}


def schema_keywords(schema, found):
    """Collect every keyword of `schema`, not descending into the names under `properties`."""
    if isinstance(schema, dict):
        for key, value in schema.items():
            found.add(key)
            for sub in (value.values() if key == "properties" else [value]):
                schema_keywords(sub, found)
    elif isinstance(schema, list):
        for sub in schema:
            schema_keywords(sub, found)
    return found


def validate(x, schema, path="$"):
    """The draft-07 errors of `x` against `schema`, for the keywords in `KEYWORDS`."""
    errors = []
    if "type" in schema:
        kinds = schema["type"] if isinstance(schema["type"], list) else [schema["type"]]
        if not any(TYPES[kind](x) for kind in kinds):
            return [f"{path}: expected {' or '.join(kinds)}, found {type(x).__name__}"]
    if "const" in schema and x != schema["const"]:
        errors.append(f"{path}: must be {schema['const']!r}")
    if "enum" in schema and x not in schema["enum"]:
        errors.append(f"{path}: {x!r} is not one of {schema['enum']}")
    if isinstance(x, str) and len(x) < schema.get("minLength", 0):
        errors.append(f"{path}: must not be empty")
    if TYPES["number"](x) and "minimum" in schema and x < schema["minimum"]:
        errors.append(f"{path}: must be at least {schema['minimum']}")
    if isinstance(x, list):
        if len(x) < schema.get("minItems", 0):
            errors.append(f"{path}: needs at least {schema['minItems']} item(s)")
        if "items" in schema:
            for i, item in enumerate(x):
                errors += validate(item, schema["items"], f"{path}[{i}]")
    if isinstance(x, dict):
        errors += [f"{path}: missing required key {key!r}"
                   for key in schema.get("required", []) if key not in x]
        for key, sub in schema.get("properties", {}).items():
            if key in x:
                errors += validate(x[key], sub, f"{path}.{key}")
    for sub in schema.get("allOf", []):
        errors += validate(x, sub, path)
    if "if" in schema and not validate(x, schema["if"], path) and "then" in schema:
        errors += validate(x, schema["then"], path)
    if "not" in schema and not validate(x, schema["not"], path):
        errors.append(f"{path}: has a shape the schema forbids")
    return errors


# --- the Lean sources ------------------------------------------------------------------------

def strip_lean(text):
    """`text` with its comments (nested block comments included) and string literals blanked
    out, line breaks kept, so that what is left is code with the original line numbers."""
    out, i, n, depth = [], 0, len(text), 0
    blank = lambda s: "".join("\n" if c == "\n" else " " for c in s)
    while i < n:
        if depth:
            if text.startswith("/-", i):
                depth, i = depth + 1, i + 2
                out.append("  ")
            elif text.startswith("-/", i):
                depth, i = depth - 1, i + 2
                out.append("  ")
            else:
                out.append(blank(text[i]))
                i += 1
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            out.append("  ")
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(blank(text[i:j]))
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            j = min(j + 1, n)
            out.append(blank(text[i:j]))
            i = j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def lean_sources():
    """The Lean files of the working tree, tracked or new, as paths relative to the root."""
    listing = subprocess.run(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "--", "*.lean"],
        cwd=ROOT, capture_output=True, text=True, check=True).stdout
    return [p for p in sorted(set(listing.split())) if (ROOT / p).exists()]


SORRY = re.compile(r"(?<![\w.'])sorry(?![\w'!?])")
MODIFIERS = r"(?:(?:private|protected|noncomputable|partial|nonrec|unsafe|public|meta)\s+)*"
DECL = re.compile(r"(?:@\[[^\]]*\]\s*)*" + MODIFIERS +
                  r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom)"
                  r"\s+(?:\(priority\s*:=\s*\w+\)\s+)?([^\s:({\[⦃]+)")
NAMESPACE = re.compile(r"namespace\s+(\S+)")
SECTION = re.compile(r"(?:@\[[^\]]*\]\s*)*(?:(?:public|noncomputable)\s+)*section\b")
END = re.compile(r"end\b")

_declared = {}


def declared_in(path):
    """The full names of the declarations written in `path`, tracking `namespace`, `section`,
    `mutual` and `end`."""
    if path not in _declared:
        names, stack = set(), []
        code = strip_lean((ROOT / path).read_text(encoding="utf-8"))
        for line in code.splitlines():
            line = line.strip()
            if m := NAMESPACE.match(line):
                stack.append(m.group(1).split("."))
            elif SECTION.match(line) or line == "mutual":
                stack.append([])
            elif END.match(line):
                if stack:
                    stack.pop()
            elif m := DECL.match(line):
                name = m.group(1)
                if name.startswith("_root_."):
                    names.add(name[len("_root_."):])
                else:
                    names.add(".".join([c for part in stack for c in part] + [name]))
        _declared[path] = names
    return _declared[path]


def as_list(value):
    return value if isinstance(value, list) else [] if value in (None, "") else [value]


# --- the checks ------------------------------------------------------------------------------

def check_schema(data):
    schema = json.loads(SCHEMA_FILE.read_text(encoding="utf-8"))
    unknown = schema_keywords(schema, set()) - KEYWORDS
    if unknown:
        fail(f"{SCHEMA_FILE.relative_to(ROOT)} uses keywords this script does not check: "
             f"{sorted(unknown)} — extend `validate` before vendoring it")
    if data.get("version") != "v0.4":
        fail(f"version is {data.get('version')!r}, but the vendored schema is v0.4")
    for error in validate(data, schema):
        fail(f"schema: {error}")


def check_license(data):
    license_id = (data.get("project") or {}).get("license", "")
    if license_id not in LICENSE_TEXT:
        fail(f"project.license {license_id!r} is not in this script's LICENSE_TEXT table")
        return
    path = ROOT / "LICENSE"
    if not path.exists():
        fail(f"project.license is {license_id!r} but there is no LICENSE file")
        return
    text = path.read_text(encoding="utf-8")
    for phrase in LICENSE_TEXT[license_id]:
        if phrase not in text:
            fail(f"LICENSE does not contain {phrase!r}, which a {license_id} license text has")


def check_sorry(data):
    status = data.get("status") or {}
    found = []
    for path in lean_sources():
        if path in SORRY_EXEMPT or path.startswith(".lake/"):
            continue
        code = strip_lean((ROOT / path).read_text(encoding="utf-8"))
        for number, line in enumerate(code.splitlines(), 1):
            found += [f"{path}:{number}"] * len(SORRY.findall(line))
    claimed = status.get("sorry_count")
    if claimed != len(found):
        where = f": {', '.join(found[:10])}" if found else ""
        fail(f"status.sorry_count is {claimed}, but the sources have {len(found)} `sorry`{where}")
    in_defs = status.get("sorry_in_definitions", 0)
    if isinstance(in_defs, int) and in_defs > len(found):
        fail(f"status.sorry_in_definitions is {in_defs}, more than the {len(found)} `sorry` found")


def solution_head(theorem):
    """The first identifier of the proof of `Comparator.<theorem>` in `comparator/Solution.lean`."""
    short = theorem.removeprefix("Comparator.")
    code = strip_lean(SOLUTION.read_text(encoding="utf-8"))
    m = re.search(r"^theorem\s+" + re.escape(short) + r"\b(.*?):=\s*(?:by\s+exact\s+)?@?([^\s()]+)",
                  code, re.S | re.M)
    return m.group(2) if m else None


def check_main_results(data):
    status = data.get("status") or {}
    results = status.get("main_results") or []
    claimed_axioms = set(status.get("axioms") or [])
    configs = {}
    for i, result in enumerate(results):
        where = f"status.main_results[{i}] ({result.get('declaration', '?')})"
        decl, file = result.get("declaration", ""), result.get("file", "")
        if not (ROOT / file).is_file():
            fail(f"{where}: file {file!r} does not exist")
        elif decl not in declared_in(file):
            fail(f"{where}: {decl} is not declared in {file}")
        if result.get("sorry_count", 0) != 0 and status.get("sorry_count") == 0:
            fail(f"{where}: sorry_count is {result['sorry_count']} but the project has none")
        axioms = set(result.get("axioms") or [])
        if not axioms <= claimed_axioms:
            fail(f"{where}: axioms {sorted(axioms - claimed_axioms)} are missing from status.axioms")
        config_path = result.get("comparator_config")
        if not config_path:
            continue
        theorem = result.get("comparator_theorem")
        if config_path not in configs:
            try:
                configs[config_path] = (json.loads((ROOT / config_path).read_text()), set())
            except (OSError, ValueError) as e:
                fail(f"{where}: cannot read comparator_config {config_path!r}: {e}")
                continue
        config, covered = configs[config_path]
        if not theorem:
            fail(f"{where}: names comparator_config {config_path} but no comparator_theorem")
            continue
        covered.add(theorem)
        if theorem not in config.get("theorem_names", []):
            fail(f"{where}: {theorem} is not in {config_path}")
        head = solution_head(theorem)
        if head != decl:
            fail(f"{where}: comparator/Solution.lean proves {theorem} by {head}, not by {decl}")
        permitted = set(config.get("permitted_axioms", []))
        if not axioms <= permitted:
            fail(f"{where}: axioms {sorted(axioms - permitted)} are not permitted by {config_path}")
    for config_path, (config, covered) in configs.items():
        for theorem in config.get("theorem_names", []):
            if theorem not in covered:
                fail(f"{config_path} checks {theorem}, which no status.main_results entry names")


def check_alignment(data):
    statements = (data.get("alignment") or {}).get("statements") or []
    named = set()
    for i, entry in enumerate(statements):
        where = f"alignment.statements[{i}] ({entry.get('source', '?')})"
        modules = as_list(entry.get("module"))
        for module in modules:
            if not (ROOT / module).is_file():
                fail(f"{where}: module {module!r} does not exist")
        for decl in as_list(entry.get("lean")):
            named.add(decl)
            if not any((ROOT / m).is_file() and decl in declared_in(m) for m in modules):
                fail(f"{where}: {decl} is not declared in {' or '.join(modules) or 'any module'}")
    for table in STATEMENT_MAP:
        book = table.read_text(encoding="utf-8")
        for name in sorted(set(re.findall(r"\\(?:decl|lean)\{([^}]*)\}", book))):
            if not any(d == name or d.endswith("." + name) for d in named):
                fail(f"the book's statement map ({table.relative_to(ROOT)}) names {name}, "
                     f"which is not under alignment")


def check_challenge_copy():
    """`comparator/Challenge.lean` copies `FiniteFreeCurves/Vocabulary.lean` exactly."""
    vocabulary = VOCABULARY.read_text(encoding="utf-8").split("\n")
    challenge = CHALLENGE.read_text(encoding="utf-8").split("\n")
    imports = [line for line in vocabulary if IMPORT.match(line)]
    if imports != [line for line in challenge if IMPORT.match(line)]:
        fail("comparator/Challenge.lean: its import lines are not those of "
             "FiniteFreeCurves/Vocabulary.lean")
    for line in imports:
        if not IMPORT.match(line).group(1).startswith("Mathlib."):
            fail(f"FiniteFreeCurves/Vocabulary.lean: `{line}` is not a Mathlib module, "
                 f"so the challenge cannot import it")
    begins = [i for i, line in enumerate(challenge) if line.startswith(COPY_BEGIN)]
    ends = [i for i, line in enumerate(challenge) if line.startswith(COPY_END)]
    if len(begins) != 1 or len(ends) != 1 or ends[0] < begins[0]:
        fail(f"comparator/Challenge.lean: expected one `{COPY_BEGIN}` line, then one `{COPY_END}` "
             f"line, around the copy of FiniteFreeCurves/Vocabulary.lean")
        return
    if COPY_FROM not in vocabulary:
        fail(f"FiniteFreeCurves/Vocabulary.lean: no `{COPY_FROM}` line to copy from")
        return
    start = begins[0] + 1
    while challenge[start].startswith("--"):  # the rest of the `BEGIN` comment
        start += 1
    copy = challenge[start:ends[0]]
    original = vocabulary[vocabulary.index(COPY_FROM):]
    while original and original[-1] == "":
        original.pop()
    if copy != original:
        first = next((i for i, (a, b) in enumerate(zip(copy, original)) if a != b),
                     min(len(copy), len(original)))
        fail(f"comparator/Challenge.lean: line {start + first + 1} is not the copy of line "
             f"{vocabulary.index(COPY_FROM) + first + 1} of FiniteFreeCurves/Vocabulary.lean; "
             f"copy the module from `{COPY_FROM}` on between the `BEGIN` and `END` lines")


def check_in_lean(data):
    status = data.get("status") or {}
    results = status.get("main_results") or []
    statements = (data.get("alignment") or {}).get("statements") or []
    expected = {}  # declaration ↦ the files it may live in
    for result in results:
        expected.setdefault(result.get("declaration", ""), set()).add(result.get("file", ""))
    for entry in statements:
        for decl in as_list(entry.get("lean")):
            expected.setdefault(decl, set()).update(as_list(entry.get("module")))
    names = sorted(d for d in expected if d)
    source = "\n".join([f"import {lib}" for lib in LIBRARIES] + [
        "open Lean in",
        "#eval show CoreM Unit from do",
        "  let env ← getEnv",
        "  for s in [" + ", ".join(json.dumps(n) for n in names) + "] do",
        "    let n := s.toName",
        "    if !env.contains n then IO.println s!\"{s}\\tMISSING\\t\" else",
        "    let m := match env.getModuleIdxFor? n with",
        "      | some i => toString env.header.moduleNames[i.toNat]!",
        "      | none => \"?\"",
        "    let axs ← collectAxioms n",
        "    IO.println s!\"{s}\\t{m}\\t{\",\".intercalate (axs.toList.map toString)}\"",
        ""])
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "CheckFormalizationYaml.lean"
        path.write_text(source, encoding="utf-8")
        run = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True,
                             text=True)
    if run.returncode != 0:
        fail("--lean: `lake env lean` failed (is `lake build` up to date?):\n"
             + (run.stdout + run.stderr).strip()[-2000:])
        return
    found = {}
    for line in run.stdout.splitlines():
        parts = line.split("\t")
        if len(parts) == 3:
            found[parts[0]] = (parts[1], set(filter(None, parts[2].split(","))))
    all_axioms = set()
    for decl in names:
        if decl not in found:
            fail(f"--lean: no output for {decl}")
            continue
        module, axioms = found[decl]
        if module == "MISSING":
            fail(f"--lean: {decl} does not exist")
            continue
        file = module.replace(".", "/") + ".lean"
        if file not in expected[decl]:
            fail(f"--lean: {decl} is declared in {file}, not in {' or '.join(sorted(expected[decl]))}")
        all_axioms |= axioms
    for i, result in enumerate(results):
        decl = result.get("declaration", "")
        if decl in found and found[decl][0] != "MISSING":
            actual, claimed = found[decl][1], set(result.get("axioms") or [])
            if actual != claimed:
                fail(f"--lean: status.main_results[{i}] ({decl}) claims axioms {sorted(claimed)}, "
                     f"but uses {sorted(actual)}")
    missing = all_axioms - set(status.get("axioms") or [])
    if missing:
        fail(f"--lean: status.axioms lacks {sorted(missing)}, used by declarations named in the file")
    return len(names)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--lean", action="store_true",
                        help="also resolve every declaration in Lean (needs `lake build`)")
    args = parser.parse_args()
    data = yaml.safe_load(YAML_FILE.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        print("formalization.yaml: not a YAML mapping")
        return 1
    check_schema(data)
    check_license(data)
    check_sorry(data)
    check_main_results(data)
    check_alignment(data)
    check_challenge_copy()
    checked_in_lean = check_in_lean(data) if args.lean else None
    for message in failures:
        print(f"formalization.yaml: {message}")
    if failures:
        print(f"formalization.yaml: {len(failures)} failure(s)")
        return 1
    results = len((data.get("status") or {}).get("main_results") or [])
    entries = len((data.get("alignment") or {}).get("statements") or [])
    suffix = f"; {checked_in_lean} declarations resolved in Lean" if args.lean else ""
    print(f"formalization.yaml: OK ({results} main results, {entries} alignment entries{suffix})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
