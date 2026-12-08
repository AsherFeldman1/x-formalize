"""Print the action of each named visibility-filtering rule.

Usage: python3 scripts/rule_actions.py vendor/x-algorithm/visibility-filtering/rules NAME...
"""
import pathlib
import re
import sys

root = pathlib.Path(sys.argv[1])
src = "\n".join(p.read_text() for p in root.glob("*.rs"))
for name in sys.argv[2:]:
    m = re.search(r"const " + name + r"\s*:[^=]*=\s*(.*?)\n\};", src, re.S)
    if not m:
        print(f"{name:55s} NOT FOUND")
        continue
    action = re.search(r"action:\s*([^\n]*)", m.group(1))
    print(f"{name:55s} {action.group(1).rstrip(',') if action else '??'}")
