# Two Lean libraries

| Library | Main statement | Proof status |
|---|---|---|
| [RudinABC](RudinABC/) | The number of squares is $O(\sqrt N)$ uniformly in the integer progression. | [The reduction to integer abc](RudinABC/Main.lean) and [the separate unconditional proof](integration/Unconditional.lean) |
| [StrongRudin](StrongRudin/) | Exact maximum for $N\ge6$, with normalized uniqueness at records for $N\ge8$. | [Joint theorem](StrongRudin/MinorEstimates.lean) with [six explicit inputs](StrongRudin/README.md#remaining-inputs) · [Proof crosswalk](StrongRudin/CROSSWALK.md) |

The libraries share one [Lake workspace](lakefile.toml), one Mathlib lock file and the definition of the square count on signed integers. The strong proof reuses the counting and normalization lemmas. It does not invoke the ordinary square-root theorem.

## Local checks

Install [elan](https://github.com/leanprover/elan) and Python 3. Run these commands from the repository root. The first downloads compiled Mathlib dependencies for both libraries on Lean 4.33.1.

```sh
bash lean/tools/fetch-cache.sh
bash lean/tools/verify.sh --clean
bash lean/tools/verify-strong.sh
```

For the separate [unconditional replay](RudinABC/README.md#unconditional-replay) with OpenAI's proof of classical integer $abc$, run `bash lean/integration/openai-abc/verify.sh`. It builds a temporary Lean 4.34.1 project with its own dependencies.
