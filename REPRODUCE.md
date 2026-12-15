# Reproducing the Lean checks

Use a fresh checkout with Git, Elan and Python 3.11 or later. The project pins Lean 4.19.0 and Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The Lake manifest pins the transitive packages. No simulation data or external proof files are needed.

Run these commands from the project root.

```sh
python3 scripts/verify.py --sources-only
lake exe cache get
lake build
lake env python3 scripts/verify.py
```

The first step verifies the three frozen file digests, the Mathlib and toolchain pins, the correspondence of source files with the Lake roots and the project source restrictions. The second retrieves precompiled dependencies. The third compiles all modules, including [EuclideanHK](lean/EuclideanHK.lean). The last step imports the complete project into another Lean process. It checks the exact types of `HK.exact_cubic`, `HK.theta_cubic` and `HK.Euclidean.cubic_lower` with explicit `@` to expose hidden arguments. For each theorem the verifier runs `#print axioms` and requires exactly `propext`, `Classical.choice` and `Quot.sound`.

To inspect the two definitions, start with [Challenge](lean/Challenge.lean) and [Exponent](lean/Exponent.lean). For the proof itself follow [Solution](lean/Solution.lean) and the [proof guide](PROOF_GUIDE.md). To check the lower bound specifically, see the family, induction and padding sections in that guide.

## Original scalar build evidence

The local verification used a newly created, empty project output directory with a read-only dependency cache. Each module was compiled in import order with warnings treated as errors, and every dependency report was parsed. A final fresh import checked the exact type and printed the dependencies of all public theorems. The clean build took 472.6 seconds using four workers. This is a local measurement.

To check the origin of the cache, the Mathlib checkout revision was read directly and the cache keys were recomputed using that revision’s `Cache.Hashing.getHashMemo` and the pinned package sources. All 6,641 keys matched. All 6,641 compiled dependency files matched the corresponding freshly unpacked files by SHA-256. Individual unchanged entries can have been built at an older commit. The content-based cache keys cover their source and imports.

The portable commands above use Lake to set up the environment. They do not require the local verification machine, the archived cache or a sibling project.

## Numerical illustration only

The five exploratory runs use binary64 arithmetic and a smaller family than the one in the proof. With Node.js (originally tested with v24.15.0), run the following from the repository root. The second command compares all events using a POSIX shell and diff.

```sh
node scripts/replay_wire.js
node scripts/replay_wire.js | diff -u evidence/wire.jsonl -
```

Each line records one run. The columns of the illustration come from `m` (end mass), `n` (population), `cells` (number of designated triples), `first` (first addition), `events[events.length-1][0]` (last addition) and `t` (exit). An event gives the round, the zero-based index of the left site in the triple and the accumulated displacement of the leftmost group. The initial state is round zero.

The program checks consecutive gaps and two-gap spans. In all five runs it stopped at the first unexpected contact, between sites zero and two. No freezing time is inferred. Rounding can affect threshold decisions. CI compares the numerical replay in its own step after the Lean checks.
