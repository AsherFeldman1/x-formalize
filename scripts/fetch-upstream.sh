#!/bin/sh
# Check out xai-org/x-algorithm at the pin (see UPSTREAM.md) into vendor/x-algorithm.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
dest="$root/vendor/x-algorithm"
pin=0045f531483f4797cfba9f326aa1faec5931761d
if [ ! -e "$dest/.git" ]; then
  git clone --quiet --filter=blob:none https://github.com/xai-org/x-algorithm "$dest"
fi
git -C "$dest" fetch --quiet origin "$pin"
git -C "$dest" checkout --quiet --detach "$pin"
echo "vendor/x-algorithm at $(git -C "$dest" rev-parse --short HEAD)"
