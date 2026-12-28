set -uo pipefail
export PATH="$HOME/.elan/bin:$PATH"
rsync -a --checksum --delete --exclude .lake --exclude lake-manifest.json ~/work/lean/ ~/build/
cd ~/build
lake build 2>&1; rc=$?
echo "BUILD_EXIT=$rc"; exit $rc
