#!/bin/sh
# Clone xai-org/x-algorithm at the pinned commit into vendor/x-algorithm.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
rev=c0101e4d732a6dd950a7eddcb428405a01565365
dest="$root/vendor/x-algorithm"
if [ ! -d "$dest/.git" ]; then
  git clone --filter=blob:none https://github.com/xai-org/x-algorithm "$dest"
fi
git -C "$dest" fetch --quiet origin "$rev"
git -C "$dest" checkout --quiet --detach "$rev"
echo "vendor/x-algorithm at $(git -C "$dest" rev-parse --short HEAD)"
