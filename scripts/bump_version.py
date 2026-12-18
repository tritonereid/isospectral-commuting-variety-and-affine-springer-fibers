#!/usr/bin/env python3
"""Prepare the next numbered research draft without changing the archived releases."""

import argparse
from datetime import datetime, timezone
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]


def prepare():
    current = (root / "VERSION").read_text().strip()
    if not re.fullmatch("[1-9][0-9]*", current):
        raise ValueError("VERSION must contain the current draft number.")
    new = str(int(current) + 1)
    old_stem, new_stem = "fiberv" + current, "fiberv" + new
    date = datetime.now(timezone.utc).date()
    files = {}
    for extension in ("tex", "pdf"):
        if (root / f"{new_stem}.{extension}").exists():
            raise FileExistsError(f"{new_stem}.{extension} already exists")
    for name in ("README.md", "CITATION.cff", "CITATION.bib", old_stem + ".tex"):
        files[name] = (root / name).read_text(encoding="utf-8")

    def replace(name, old, updated, count=None):
        actual = files[name].count(old)
        if not actual or (count is not None and count != actual):
            raise ValueError(f"Check {old!r} in {name} before updating.")
        files[name] = files[name].replace(old, updated)

    link = re.search(rf"\[Version {current}\]\((https://[^)]+/releases/tag/v){current}\)", files["README.md"])
    if not link:
        raise ValueError("Check the current release link in README.md.")
    release = link[1]
    replace("README.md", f"[Version {current}]({release}{current})",
            f"[Version {new}]({release}{new})", 1)
    for ext in (".tex", ".pdf"):
        replace("README.md", old_stem + ext, new_stem + ext)
    previous = (
        f"Previous version · [v{current} release]({release}{current}) "
        f"· [PDF]({old_stem}.pdf) · [LaTeX]({old_stem}.tex)"
    )
    files["README.md"], n = re.subn(
        r"^Previous version · .+$", previous, files["README.md"], flags=re.M
    )
    if n != 1:
        raise ValueError("Check the previous version links in README.md.")
    replace(old_stem + ".tex", "Research draft, version " + current,
            "Research draft, version " + new, 2)
    replace("CITATION.cff", f'version: "{current}"', f'version: "{new}"', 2)
    replace("CITATION.bib", f"version {current}", f"version {new}", 1)
    for name in ("CITATION.bib", "CITATION.cff"):
        replace(name, "/tag/v" + current, "/tag/v" + new, 1)
    for name, pattern, value in [
        ("CITATION.cff", r"^date-released: \d{4}-\d{2}-\d{2}$", f"date-released: {date}"),
        ("CITATION.cff", r"^  year: \d{4}$", f"  year: {date.year}"),
        ("CITATION.bib", r"^  year = \{\d{4}\},$", f"  year = {{{date.year}}},"),
    ]:
        files[name], n = re.subn(pattern, value, files[name], flags=re.M)
        if n != 1:
            raise ValueError(f"Check publication date in {name}.")
    files[new_stem + ".tex"] = files.pop(old_stem + ".tex")
    files["VERSION"] = new + "\n"
    return old_stem, new_stem, files


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--dry-run", action="store_true")
    args = cli.parse_args()
    old, new, files = prepare()
    print(f"{old} -> {new}")
    if not args.dry_run:
        for name, text in files.items():
            (root / name).write_text(text, encoding="utf-8")
        print(f"Edit {new}.tex, run latexmk -pdf {new}.tex, and check README links and page count.")
        print(f"Keep {old}.tex and {old}.pdf. Commit the new source and metadata for GitHub Actions.")
