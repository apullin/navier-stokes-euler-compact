# Compaction History & Problem Partitioning

- `burndown_curve.csv`: Timestamped token and module-count trajectory from `8,168,044` tokens (`2,657` files) to `1,182,004` tokens (`41` library files) prior to splitting out `PDE/`.
- `reduction_log.jsonl`: Sanitized per-commit reduction log (`timestamp_utc`, `domain`, `track`, `model_family`, `delta_tokens`, `total_tokens_after`, `note`).

## Partition Tracks (Worker Commits Prior to Trunk Integration)

| Track | Verified Commits | Cumulative Branch Delta (Tokens) |
| :--- | ---: | ---: |
| `ns-kernel-slicer` | 336 | -3,001,046 |
| `ns-wave-and-jet-spine` | 1,345 | -1,333,492 |
| `ns-slow-base-and-cones` | 178 | -1,118,874 |
| `euler-core-spine-refactor` | 187 | -1,047,408 |
| `euler-stage-evolution-spine` | 143 | -965,694 |
| `euler-kernel-slicer` | 135 | -907,728 |
| `structural-refactor` | 35 | -903,625 |
| `euler-module-consolidator` | 69 | -769,148 |
| `ns-fourier-sobolev-spine` | 307 | -720,275 |
| `ns-module-consolidator` | 865 | -667,007 |
| `ns-particular-and-cycle-core` | 251 | -627,403 |
| `static-import-prune` | 1 | -602,587 |
| `ns-core-spine-refactor` | 59 | -492,883 |
| `ns-particular-and-packet-core` | 41 | -423,888 |
| `euler-fourier-sobolev-spine` | 352 | -411,692 |
| `euler-particular-and-packet-core` | 577 | -360,757 |
| `euler-packet-and-tower-core` | 84 | -229,669 |
| `euler-local-inliner` | 398 | -80,077 |
| `parallel-peephole-pass` | 25 | -76,932 |
| `ns-local-inliner` | 440 | -50,124 |
| `ns-ast-tactic-golfer` | 28 | -39,593 |
| `euler-ast-tactic-golfer` | 46 | -35,994 |
| `ast-tactic-golfer` | 7 | -7,391 |

*(Note: branch deltas reflect individual track commits prior to 3-way trunk deduplication alongside the `trunk-integrator` and `euler-integrator` lanes.)*
