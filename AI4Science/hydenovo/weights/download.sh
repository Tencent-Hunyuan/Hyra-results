#!/usr/bin/env bash
# Download HyDeNovo-1.0 weights (flow.safetensors, bio_vavae.safetensors, and
# sitehead_v15_unified.safetensors) from the GitHub Release and verify SHA-256.
# The repository is public; GITHUB_TOKEN is optional and only helps with API rate limits.
set -euo pipefail
cd "$(dirname "$0")"

REPO="${HYDENOVO_REPO:-Tencent-Hunyuan/Hyra-results}"
TAG="${HYDENOVO_TAG:-hydenovo-weights}"
FLOW_SHA=acb2e545e3c0b3f753223c6dd3ad1315ed7d9cfb2477ad460ab24358c7ce921f
AE_SHA=02c44c2f3e0334d642c100ff8ad94f5e75438b61847eabda0ff56cd52582b310
SITEHEAD_SHA=2cedd80c7544114dfafb4ca6e32d6c294cc034c271cb6ba1ff9fe7c12669f458

if [ -n "${GITHUB_TOKEN:-}" ]; then
  CURL=(curl -fL -H "Authorization: Bearer $GITHUB_TOKEN")
else
  CURL=(curl -fL)
fi

for name in flow.safetensors bio_vavae.safetensors sitehead_v15_unified.safetensors; do
  "${CURL[@]}" -o "$name" "https://github.com/$REPO/releases/download/$TAG/$name"
done

printf '%s  flow.safetensors\n%s  bio_vavae.safetensors\n%s  sitehead_v15_unified.safetensors\n' \
  "$FLOW_SHA" "$AE_SHA" "$SITEHEAD_SHA" | sha256sum -c -
echo "Weights ready in $(pwd)"
