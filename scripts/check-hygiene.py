#!/usr/bin/env python3
"""Static hygiene checks for the `ConvexGeom` Lean library.

Checks enforced by default:
1. File size limit: every `.lean` file under `ConvexGeom/` stays below `--max-lines` (default 1500).
2. Dependency layering: modules under `ConvexGeom/Util/` import only core/Mathlib or other
   `ConvexGeom.Util.*` modules.
3. Duplicate public declaration names across `ConvexGeom/`.
4. Unused `private` declarations within a file.
5. Disallowed low-level patterns that have shared Mathlib or library replacements:
   - manual `Measure.comap_apply` with `Subtype.val_injective` (use `comap_subtype_coe_apply`,
     `measurePreserving_subtype_coe`, `lintegral_subtype_comap`, or `integral_subtype_comap`);
   - direct `homeomorphUnitSphereProd` calls outside `ConvexGeom/Spherical/Polar.lean`,
     `ConvexGeom/Spherical/Integration.lean`, and `ConvexGeom/Probability/GaussianMeasure.lean`.
6. Repeated proof/code blocks (normalized sliding-window clone check of length >= `--min-clone-lines`).

Use `--report-long` to print declarations exceeding `--long-decl-lines` lines (advisory only).
"""
from __future__ import annotations

import argparse
import re
import sys
from collections import defaultdict
from pathlib import Path

IMPORT_RE = re.compile(r"^\s*(?:public\s+)?import\s+(\S+)", re.MULTILINE)
DECL_RE = re.compile(
    r"^(?P<mods>(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|structure|class|inductive)\s+"
    r"(?P<name>[A-Za-z_][A-Za-z0-9_'.]*)"
)
NAMESPACE_RE = re.compile(r"^namespace\s+([A-Za-z0-9_.]+)")
END_RE = re.compile(r"^end(?:\s+([A-Za-z0-9_.]+))?\s*$")

POLAR_ALLOWED_FILES = {
    "ConvexGeom/Spherical/Polar.lean",
    "ConvexGeom/Spherical/Integration.lean",
    "ConvexGeom/Probability/GaussianMeasure.lean",
}


def strip_comments(text: str) -> list[tuple[int, str]]:
    """Return `(1-indexed line number, code without comments)` for each line."""
    lines = text.splitlines()
    out: list[tuple[int, str]] = []
    depth = 0
    for idx, line in enumerate(lines, start=1):
        i = 0
        n = len(line)
        buf: list[str] = []
        while i < n:
            if depth == 0 and line[i : i + 2] == "--":
                break
            if line[i : i + 2] == "/-":
                depth += 1
                i += 2
                continue
            if depth > 0 and line[i : i + 2] == "-/":
                depth -= 1
                i += 2
                continue
            if depth == 0:
                buf.append(line[i])
            i += 1
        out.append((idx, "".join(buf)))
    return out


def normalize_line(line: str) -> str:
    return " ".join(line.split())


def check_file_lengths(files: list[Path], root: Path, max_lines: int) -> list[str]:
    errors: list[str] = []
    for path in files:
        nlines = len(path.read_text(encoding="utf-8").splitlines())
        if nlines >= max_lines:
            rel = path.relative_to(root).as_posix()
            errors.append(f"{rel}: {nlines} lines (limit: < {max_lines})")
    return errors


def check_util_layering(files: list[Path], root: Path) -> list[str]:
    errors: list[str] = []
    for path in files:
        rel = path.relative_to(root).as_posix()
        if not rel.startswith("ConvexGeom/Util/"):
            continue
        text = path.read_text(encoding="utf-8")
        for m in IMPORT_RE.finditer(text):
            mod = m.group(1)
            if mod.startswith("ConvexGeom.") and not mod.startswith("ConvexGeom.Util."):
                errors.append(
                    f"{rel}: Util module must not import domain module `{mod}`"
                )
    return errors


def check_decls(files: list[Path], root: Path) -> tuple[list[str], list[tuple[int, str, int, str]]]:
    errors: list[str] = []
    public_decls: dict[str, list[str]] = defaultdict(list)
    decl_spans: list[tuple[int, str, int, str]] = []

    for path in files:
        rel = path.relative_to(root).as_posix()
        text = path.read_text(encoding="utf-8")
        code_lines = strip_comments(text)
        ns_stack: list[str] = []
        file_decls: list[tuple[int, str, bool]] = []

        for lineno, raw in code_lines:
            stripped = raw.strip()
            if not stripped:
                continue
            m_ns = NAMESPACE_RE.match(stripped)
            if m_ns:
                ns_stack.append(m_ns.group(1))
                continue
            m_end = END_RE.match(stripped)
            if m_end and m_end.group(1) and ns_stack and ns_stack[-1] == m_end.group(1):
                ns_stack.pop()
                continue
            m_decl = DECL_RE.match(raw)
            if m_decl:
                mods = m_decl.group("mods").split()
                name = m_decl.group("name")
                is_private = "private" in mods
                is_protected = "protected" in mods
                file_decls.append((lineno, name, is_private))
                if not is_private and not is_protected:
                    full_name = ".".join(ns_stack + [name]) if ns_stack else name
                    public_decls[full_name].append(f"{rel}:{lineno}")

        total_lines = len(code_lines)
        for i, (start, name, is_private) in enumerate(file_decls):
            end = file_decls[i + 1][0] - 1 if i + 1 < len(file_decls) else total_lines
            decl_spans.append((end - start + 1, rel, start, name))
            if is_private:
                base = name.split(".")[-1]
                pat = re.compile(rf"(?<![A-Za-z0-9_']){re.escape(base)}(?![A-Za-z0-9_'])")
                refs = sum(
                    1
                    for ln, line in code_lines
                    if ln != start and pat.search(line)
                )
                if refs == 0:
                    errors.append(f"{rel}:{start}: unused private declaration `{name}`")

    for full_name, locs in sorted(public_decls.items()):
        if len(locs) > 1:
            errors.append(
                f"duplicate public declaration `{full_name}` at {', '.join(locs)}"
            )

    return errors, decl_spans


def check_patterns(files: list[Path], root: Path) -> list[str]:
    errors: list[str] = []
    for path in files:
        rel = path.relative_to(root).as_posix()
        code_lines = strip_comments(path.read_text(encoding="utf-8"))
        joined = "\n".join(line for _, line in code_lines)

        if "Measure.comap_apply" in joined and "Subtype.val_injective" in joined:
            for lineno, line in code_lines:
                if "Measure.comap_apply" in line:
                    errors.append(
                        f"{rel}:{lineno}: manual `Measure.comap_apply` with "
                        "`Subtype.val_injective`; use `comap_subtype_coe_apply`, "
                        "`measurePreserving_subtype_coe`, `lintegral_subtype_comap`, "
                        "or `integral_subtype_comap`"
                    )

        if rel not in POLAR_ALLOWED_FILES:
            for lineno, line in code_lines:
                if "homeomorphUnitSphereProd" in line:
                    errors.append(
                        f"{rel}:{lineno}: direct use of `homeomorphUnitSphereProd`; "
                        "use `ConvexGeom.Spherical.Polar` or `ConvexGeom.Spherical.Integration`"
                    )
    return errors


def check_clones(
    files: list[Path], root: Path, window: int, min_clone_lines: int
) -> list[str]:
    file_streams: list[tuple[str, list[tuple[int, str]]]] = []
    index: dict[tuple[str, ...], list[tuple[int, int]]] = defaultdict(list)

    for fidx, path in enumerate(files):
        rel = path.relative_to(root).as_posix()
        norm_lines = [
            (ln, normalize_line(line))
            for ln, line in strip_comments(path.read_text(encoding="utf-8"))
            if normalize_line(line)
        ]
        file_streams.append((rel, norm_lines))
        texts = [t for _, t in norm_lines]
        for pos in range(len(texts) - window + 1):
            key = tuple(texts[pos : pos + window])
            index[key].append((fidx, pos))

    seen_pairs: set[tuple[int, int, int, int]] = set()
    clones: list[tuple[int, str, int, int, str, int, int]] = []

    for occs in index.values():
        if len(occs) < 2:
            continue
        for i in range(len(occs)):
            f1, p1 = occs[i]
            rel1, s1 = file_streams[f1]
            for j in range(i + 1, len(occs)):
                f2, p2 = occs[j]
                if f1 == f2 and p2 < p1 + window:
                    continue
                rel2, s2 = file_streams[f2]
                # Only start from the maximal beginning of a matching run.
                if p1 > 0 and p2 > 0 and s1[p1 - 1][1] == s2[p2 - 1][1]:
                    continue
                k = window
                while (
                    p1 + k < len(s1)
                    and p2 + k < len(s2)
                    and s1[p1 + k][1] == s2[p2 + k][1]
                ):
                    if f1 == f2 and p1 + k >= p2:
                        break
                    k += 1
                if k >= min_clone_lines:
                    sig = (f1, p1, f2, p2)
                    if sig not in seen_pairs:
                        seen_pairs.add(sig)
                        clones.append(
                            (
                                k,
                                rel1,
                                s1[p1][0],
                                s1[p1 + k - 1][0],
                                rel2,
                                s2[p2][0],
                                s2[p2 + k - 1][0],
                            )
                        )

    clones.sort(key=lambda item: (-item[0], item[1], item[2], item[4], item[5]))
    errors: list[str] = []
    for k, rel1, a1, b1, rel2, a2, b2 in clones:
        errors.append(
            f"repeated block ({k} normalized lines): "
            f"{rel1}:{a1}-{b1} <-> {rel2}:{a2}-{b2}"
        )
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--max-lines",
        type=int,
        default=1500,
        help="Strict upper bound on lines per file under ConvexGeom/ (default: 1500).",
    )
    parser.add_argument(
        "--min-clone-lines",
        type=int,
        default=12,
        help="Minimum normalized line count to flag a repeated block (default: 12).",
    )
    parser.add_argument(
        "--report-clones",
        action="store_true",
        help="Print repeated blocks as advisory output without failing.",
    )
    parser.add_argument(
        "--report-long",
        action="store_true",
        help="Print declarations at or above --long-decl-lines (advisory only).",
    )
    parser.add_argument(
        "--long-decl-lines",
        type=int,
        default=200,
        help="Threshold for --report-long (default: 200).",
    )
    args = parser.parse_args()

    root = Path(__file__).resolve().parents[1]
    files = sorted((root / "ConvexGeom").rglob("*.lean"))

    errors: list[str] = []
    errors.extend(check_file_lengths(files, root, args.max_lines))
    errors.extend(check_util_layering(files, root))
    decl_errors, decl_spans = check_decls(files, root)
    errors.extend(decl_errors)
    errors.extend(check_patterns(files, root))

    clone_errors = check_clones(files, root, window=6, min_clone_lines=args.min_clone_lines)
    if args.report_clones:
        if clone_errors:
            print(f"Repeated blocks (>= {args.min_clone_lines} normalized lines):")
            for msg in clone_errors:
                print(f"  - {msg}")
    else:
        errors.extend(clone_errors)

    if args.report_long:
        long_decls = sorted(
            (span for span in decl_spans if span[0] >= args.long_decl_lines),
            reverse=True,
        )
        print(f"Declarations >= {args.long_decl_lines} lines ({len(long_decls)}):")
        for length, rel, start, name in long_decls:
            print(f"  {length:4d}  {rel}:{start}  {name}")

    if errors:
        print(f"Hygiene check FAILED ({len(errors)} issue(s)):", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1

    print(f"Hygiene check PASSED ({len(files)} files checked).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
