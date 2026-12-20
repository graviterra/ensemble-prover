# Putnam results and evaluation scope

**Ensemble Prover solved 672 of 672 problems in PutnamBench’s Lean with answer track.**
In this track the answer is supplied. The prover must produce a proof that Lean
accepts.

The [PutnamBench leaderboard](https://trishullab.github.io/PutnamBench/leaderboard.html#leanWithAnswer:~:text=Ensemble%20Prover%20%28Claude%20Code%2C%20Codex%2C%20APIs%29)
lists the result under “Ensemble Prover (Claude Code, Codex, APIs)” on November 9, 2026.
The [benchmark data](https://trishullab.github.io/PutnamBench/results.json)
attribute 328 proofs to Claude Code, 264 to Codex and 80 to direct APIs.

The total counts problems solved at least once across multiple runs, models and
budgets. It does not predict how often a single attempt will succeed.

Each `putnam_YEAR_aN` / `putnam_YEAR_bN` identifier counts once across current and
archived solutions. Duplicate proofs and repeat solves do not increase the count.
The proof files are not bundled with this repository.

## Corpus coverage

| Problem years | Distinct problems with saved solutions |
| --- | ---: |
| 1962–1969 | 90 |
| 1970–1979 | 101 |
| 1980–1989 | 98 |
| 1990–1999 | 103 |
| 2000–2009 | 103 |
| 2010–2019 | 111 |
| 2020–2025 | 66 |
| **Total** | **672** |

The table covers the problems included in PutnamBench. Some historical Putnam
problems from these years fall outside the benchmark.

## Verification and evaluation scope

Saved solutions retain individual verification and axiom records. The cumulative
count does not imply that every historical artifact meets the current export
policy. Use a verified export for the intended theorem and Lean project when
reporting a formal result.

## Reading proof-search results

A recorded helper can be useful progress while the original theorem remains
unresolved. An internal root solve still needs its export check. Treat a
**verified export**, checked against the intended theorem and project, as the
proof certificate. For natural-language input, separately inspect whether the
formal statement represents the intended claim.

See [how to determine whether a run succeeded](USER_GUIDE.md#11-determine-whether-a-run-succeeded)
and [standalone exports](USER_GUIDE.md#12-standalone-exports-and-proof-graphs).
