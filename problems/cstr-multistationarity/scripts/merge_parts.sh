#!/bin/bash
# Bring the GOOD Lean files, certificate jsons and reports of the worker branches into the
# current branch, and add the new modules to lean/CSTR.lean. Usage: merge_parts.sh <branch>...
set -e
cd "$(git rev-parse --show-toplevel)"
P=problems/cstr-multistationarity
for b in "$@"; do
  git fetch -q origin "+refs/heads/$b:refs/remotes/origin/$b" || { echo "no branch $b"; continue; }
  files=$(git diff --name-only --diff-filter=A HEAD...origin/$b -- "$P/lean/CSTR/" "$P/catalog/")
  [ -z "$files" ] && { echo "$b: nothing new"; continue; }
  git checkout "origin/$b" -- $files
  for f in $files; do
    case "$f" in
      *.lean) m=$(basename "$f" .lean)
              grep -q "^import CSTR.$m\$" $P/lean/CSTR.lean || echo "import CSTR.$m" >> $P/lean/CSTR.lean ;;
    esac
  done
  echo "$b: $(echo "$files" | wc -l) files"
done
