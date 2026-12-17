# Reproduction

Run the commands below from the repository root using Bash on Linux. The original archive used x86-64 Linux, Git, Python 3.12.16 (standard library only), Lean 4.35.0-rc2 and Tectonic 0.17.0. Use Python 3.10 or later. The initial setup needs internet access.

## 1. Check the downloaded files

```bash
sha256sum -c verification/SHA256SUMS
```

This checks the release bytes, including the archived logs. It does not rebuild anything. Use a checkout with LF line endings.

## 2. Prepare Mathlib

Install Lean with [elan](https://github.com/leanprover/elan) and make its commands available on PATH, or put the matching Lean distribution's bin directory first on PATH. Mathlib is fixed to a Git commit. Its own tracked lake-manifest.json pins all transitive packages. Keep the checkout outside this repository.

```bash
set -euo pipefail
root="$PWD"
rev="$(cat lean/mathlib-rev)"
ml="$(mktemp -d)/mathlib4"
git init -q "$ml"
git -C "$ml" remote add origin https://github.com/leanprover-community/mathlib4.git
git -C "$ml" fetch --depth=1 origin "$rev"
git -C "$ml" checkout -q --detach FETCH_HEAD
cmp lean/lean-toolchain "$ml/lean-toolchain"
mapfile -t modules < <(sed -n 's/^import \(Mathlib.*\)/\1/p' lean/*.lean | sort -u)
(cd "$ml" && lake exe cache get "${modules[@]}")
```

Wait for cache decompression to finish. If a cache is unavailable, build the same imports with `(cd "$ml" && lake build "${modules[@]}")`. To reuse an existing clean checkout, set `ml` to its absolute path. The verifier runs inside that Lake environment. Do not run a dependency update.

## 3. Compile and audit

```bash
set -euo pipefail
out="$(mktemp -d)"
bash verification/verify.sh "$ml" | tee "$out/lean.log"
diff -u <(tail -n +3 verification/lean.log) <(tail -n +3 "$out/lean.log")
python3 verification/examples.py | tee "$out/examples.log"
diff -u verification/examples.log "$out/examples.log"
```

The first two log lines identify Mathlib and Lean. The version line may vary by platform. The script checks the revision, tracked working tree, toolchain and source inventory, then compiles each local module with warnings as errors in a new temporary directory. It generates a Lean audit for all 46 top-level theorem declarations in this source layout and checks every dependency report. The two output comparisons should be empty. The finite tests can also run alone without Lean.

## 4. Finite checks for the induced extension (page 5)

Run Python 3.10+ without -O. No external packages are needed.

```bash
python3 verification/extension.py > /tmp/ramsey-extension-$$.log
diff -u verification/extension.log /tmp/ramsey-extension-$$.log
```

For orders 4 to 7, test all labeled triangle-free graphs with a vertex of degree at least three. At order 8 additionally require independence number at most three. Each graph uses one deterministic choice of neighbors. The two counts are the direct and switched choices of the edge, respectively. These checks do not establish the universal proposition. For v1.1 the full Lean replay reproduced the original log. Run python3 -B verification/cycle.py and compare its output with verification/cycle.log to check the corrected sources and the v1.0 counterexample.

## 5. Build the article

```bash
build="$(mktemp -d)"
cp paper/ramsey.tex "$build/"
(cd "$build" && pdflatex -halt-on-error ramsey.tex && pdflatex -halt-on-error ramsey.tex && pdflatex -halt-on-error ramsey.tex)
pdfinfo "$build/ramsey.pdf"
```

Use TeX Live with Latin Modern, AMS packages, geometry, booktabs, xcolor, microtype and hyperref. The bibliography and diagram are embedded. The supplied revision has seven A4 pages. PDF bytes can vary with fonts, timestamps and engine versions.
