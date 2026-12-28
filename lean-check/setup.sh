set -euo pipefail
# elan from the official release archive, not a piped installer.
mkdir -p ~/elan-dl && cd ~/elan-dl
curl -fsSLO https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz
sha256sum elan-x86_64-unknown-linux-gnu.tar.gz
tar xzf elan-x86_64-unknown-linux-gnu.tar.gz
./elan-init -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
# Persistent build folder, separate from the synced folder (sync replaces it).
mkdir -p ~/build
rsync -a --exclude .lake ~/work/lean/ ~/build/
cd ~/build
lake --version
test -f lake-manifest.json || lake update
lake exe cache get
git -C .lake/packages/mathlib rev-parse HEAD
echo SETUP_OK
