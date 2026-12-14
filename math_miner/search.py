"""Find candidate Lean declarations with Loogle's public search API."""

import json
from urllib.parse import urlencode
from urllib.request import urlopen

from .plan import MinerError


def lookup(query, limit):
    if not query.strip() or limit < 1:
        raise MinerError("Lookup needs a non-empty query and a positive result limit.")
    url = "https://loogle.lean-lang.org/json?" + urlencode({"q": query})
    try:
        with urlopen(url, timeout=20) as response:
            result = json.load(response)
    except (OSError, ValueError) as error:
        raise MinerError(f"Loogle lookup failed: {error}") from error
    if "error" in result:
        raise MinerError(f"Loogle rejected the query: {result['error']}")
    if not isinstance(result.get("hits"), list):
        raise MinerError("Loogle returned an unrecognized result.")
    return {
        "provider": "Loogle",
        "query": query,
        "count": result.get("count", len(result["hits"])),
        "candidates": result["hits"][:limit],
    }
