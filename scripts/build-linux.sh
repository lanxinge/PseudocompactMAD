#!/usr/bin/env bash
set -euo pipefail

if [[ "$(uname -s)" != Linux ]]; then
    printf '%s\n' 'This script uses Linux caches. Run lake build on other systems.' >&2
    exit 1
fi

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
lake --keep-toolchain update YesMetaZFC

upstream=.lake/packages/YesMetaZFC
marker="$upstream/.lake/build/.pseudocompactmad-lean-cache"
key="$(git -C "$upstream" rev-parse HEAD) $(lean --version)"

# 恢复工具校验提交、源码和工具链，并在恢复失败时保留原构建目录。
if [[ -f "$marker" && "$(<"$marker")" == "$key" ]]; then
    printf '%s\n' 'Reusing the restored YesMetaZFC cache.'
elif (cd -- "$upstream" && python3 scripts/lean_cache.py get); then
    printf '%s\n' "$key" > "$marker"
else
    printf '%s\n' 'Upstream cache unavailable. Lake will build missing dependencies from source.' >&2
fi

# 上游 Release 已由其缓存工具处理，Lake 直接使用本地构建产物。
exec lake --no-cache build "$@"
