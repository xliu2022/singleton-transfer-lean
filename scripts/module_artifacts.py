"""Integrity checks for a Lean public module and its companion artifacts."""
import hashlib

SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig')


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def artifact_hashes(olean):
    paths = {suffix: olean.with_suffix(suffix) for suffix in SUFFIXES}
    if not all(path.is_file() for path in paths.values()):
        return None
    return {suffix: digest(path) for suffix, path in paths.items()}


def artifacts_match(row, olean):
    recorded = row.get('artifact_sha256')
    return (isinstance(recorded, dict) and set(recorded) == set(SUFFIXES)
            and recorded['.olean'] == row.get('olean_sha256')
            and artifact_hashes(olean) == recorded)
