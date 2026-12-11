#!/bin/sh
# Check out xai-org/x-algorithm at the two pins (see UPSTREAM.md):
#   vendor/x-algorithm          visibility filtering (XFormalize/, aeneas/engine)
#   vendor/x-algorithm-ranking  ranking (aeneas/scoring)
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
fetch() {
  dest="$root/vendor/$1"
  if [ ! -e "$dest/.git" ]; then
    git clone --quiet --filter=blob:none https://github.com/xai-org/x-algorithm "$dest"
  fi
  git -C "$dest" fetch --quiet origin "$2"
  git -C "$dest" checkout --quiet --detach "$2"
  echo "vendor/$1 at $(git -C "$dest" rev-parse --short HEAD)"
}
fetch x-algorithm c0101e4d732a6dd950a7eddcb428405a01565365
fetch x-algorithm-ranking 0045f531483f4797cfba9f326aa1faec5931761d
