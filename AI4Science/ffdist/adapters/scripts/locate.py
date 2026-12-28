"""Package file locator for adapters whose pinned inputs name absolute paths of the authors' tree.

Every caller checks the sha256 of what it reads, so WHERE a file is found cannot change what is accepted; this only maps a
recorded path onto its logical, project-relative form and looks it up in, in order: the data roots in $CD_DATA (':'-separated,
set by ffdist_frontdoor.py --data), then the package mirror production/mirror/. The original absolute path itself is never opened.
Containment is at the level of logical paths (no absolute paths, no '..'); symlinks inside a data root are followed, because the
release staging is itself a symlink tree. Soundness never depends on location: every located file is checked by its sha256 pin. With CD_STRICT_CONTAINMENT=1
(ffdist_frontdoor.py --strict-containment) a file whose symlink-resolved location is outside the data roots and the package is refused.
"""
import os
from pathlib import Path

PREFIXES = tuple(p for p in os.environ.get('FFDIST_STRIP_PREFIXES', '').split(':') if p)
MIRROR = Path(__file__).resolve().parents[1] / 'production' / 'mirror'


def logical(p):
    p = str(p)
    for pre in PREFIXES:
        if p.startswith(pre):
            p = p[len(pre):]
            break
    else:
        if p.startswith('/'):
            raise ValueError('path outside the logical project layout: ' + p)
    if p.startswith('/') or '//' in p or '..' in Path(p).parts or p in ('', '.') or p.endswith('/') or '/./' in '/' + p + '/':
        raise ValueError('path is not a plain relative path: ' + p)
    return p


def locate(p):
    rel = logical(p)
    roots = [r for r in os.environ.get('CD_DATA', '').split(':') if r] + [str(MIRROR)]
    for root in roots:
        q = Path(root) / rel
        if q.exists():
            if os.environ.get('CD_STRICT_CONTAINMENT') == '1':   # symlink-resolved location must stay under an allowed root
                real = os.path.realpath(q); allowed = [os.path.realpath(r) for r in roots[:-1]] + [os.path.realpath(MIRROR.parents[1])]
                if not any(real == a or real.startswith(a + os.sep) for a in allowed):
                    raise ValueError('resolves outside the data roots and the package (strict containment): ' + rel)
            return q
    raise FileNotFoundError('not in $CD_DATA or the package mirror: ' + rel)
