#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "${1:?Pass the path to a clean checkout of Mathlib}"
test "$(git rev-parse HEAD)" = "$(cat "$root/lean/mathlib-rev")"
lake env python3 "$root/verification/check.py"
