"""Compare the lightweight modules with a local Counting Room checkout."""
from argparse import ArgumentParser
from pathlib import Path

parser = ArgumentParser(description=__doc__)
parser.add_argument("counting_room", type=Path)
args = parser.parse_args()
base = Path(__file__).resolve().parents[1]
prices = base / "lean/EthFollowup/Barriers/Grid33Prices"
grid = args.counting_room / "research/tulsyan"
modules = [prices / f"{name}.lean" for name in ("Prices", "Model", "Plane", "Polygon", "Theorem")]
modules.append(base / "research/Grid33TwoCuts.lean")
# The pinned Counting Room revision predates two documentation corrections.
# Match the complete lines so any further edits still fail the comparison.
comments = {
    "Prices.lean": (
        "/-! An interface to Euclidean prices, §1–2 of the November 24 preprint.",
        "/-! Euclidean prices from §§1–2 of the 10 December 2026 revision cited in the grid note.",
    ),
    "Theorem.lean": (
        "/-- Conjecture 4.15 for alphabets with at least 28.854 bits. -/",
        "/-- Assuming Euclidean prices (`EP`), the ninth-power bound holds for alphabets with at least 28.854 bits. -/",
    ),
}
for local in modules:
    source = local.read_bytes()
    normalized = b"".join(
        line.replace(b"import EthFollowup.Barriers.Grid33Prices.", b"import ", 1)
        if line.startswith(b"import ") else line
        for line in source.splitlines(keepends=True)
    )
    expected = (grid / local.name).read_bytes()
    if local.name in comments:
        before, after = comments[local.name]
        expected = expected.replace((before + "\n").encode(), (after + "\n").encode(), 1)
    if normalized != expected:
        raise SystemExit(f"Source mismatch in {local.name}")
    print(f"Matched {local.name}")
