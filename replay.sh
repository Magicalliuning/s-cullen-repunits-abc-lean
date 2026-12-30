#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

lean --version
lake --version
! grep -rnE '\b(sorry|admit|native_decide)\b|^axiom\b' SCullenRepunits SCullenRepunits.lean Audit.lean
lake exe cache get || true
lake build SCullenRepunits Audit
lake env lean -DwarningAsError=true Audit.lean
echo "REPLAY_SUCCESS"
