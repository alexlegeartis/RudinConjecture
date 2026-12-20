# Squares in arithmetic progressions

[Ordinary Rudin · PDF](preprint/rudin-abc/rudin-abc.pdf) · [Strong and super-strong Rudin · PDF](preprint/strong-rudin/strong-rudin.pdf) · [How to verify](#verification) · [Proof crosswalk](lean/StrongRudin/CROSSWALK.md) · [Five Lean inputs](lean/StrongRudin/README.md#remaining-inputs)

Let $Q(N)$ be the largest number of squares, including zero, in a nonconstant integer arithmetic progression of length $N$. Let $Q_{24}(N)$ count them in $1+24n$ for $0\le n<N$.

| Result | Statement | Proof status |
|---|---|---|
| [Ordinary Rudin](preprint/rudin-abc/) | $Q(N)=O(\sqrt N)$ | The paper reduces the bound to integer $abc$. A [separate Lean proof](lean/integration/Unconditional.lean) supplies this input from OpenAI's integer $abc$ theorem. |
| [Strong and super-strong Rudin](preprint/strong-rudin/) | $Q(N)=Q_{24}(N)$ for $N\ge6$, with uniqueness at records for $N\ge8$. | Computer-assisted proof assuming [OpenAI, Theorem 2.1 and Lemma 2.4](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf). The [Lean formalization](lean/StrongRudin/) is partial. |

Lean proves the [determinant argument in §§4–5](lean/StrongRudin/ThreeColumn.lean). For $K\ge249$ hits, a shortest counterexample must satisfy $32K\le3\log q$. The [joint theorem](lean/StrongRudin/Main.lean) still takes [five inputs](lean/StrongRudin/README.md#remaining-inputs) — `Through52`, `Unique52`, `Certificate 8 12`, `Certificate 20 101` and `ThreeLocalEstimates`. Lean [identifies and bounds the archimedean mean](lean/StrongRudin/WeightedArchimedean.lean) and derives `Upper` from the [three remaining local inequalities](lean/StrongRudin/CROSSWALK.md#the-three-open-local-inequalities).

## Verification

From the repository root, follow the [Lean setup](lean/README.md) and [computation requirements](research/verification/spectral.md#reproduce).

```sh
# Build both libraries and audit their axioms
bash lean/tools/fetch-cache.sh
bash lean/tools/verify.sh --clean
bash lean/tools/verify-strong.sh

# Reproduce the scalar checks and the 9-hit search
make -C research check-spectral check-spectral-records THREADS=2
```

[Proof CI](.github/workflows/proof.yml) runs these checks and rebuilds both papers. The [unconditional replay for ordinary Rudin](lean/RudinABC/README.md#unconditional-replay) runs in its [own workflow](.github/workflows/unconditional-rudin.yml) with a separate Lean toolchain.

```sh
# Ordinary Rudin with OpenAI's integer abc proof
bash lean/integration/openai-abc/verify.sh

# Additional checks for strong Rudin outside proof CI
make -C research check-spectral-window THREADS=7
bash checks/replay_small.sh
python3 checks/verify_search.py
python3 checks/verify_anchor.py
```

The first command for strong Rudin runs the 21-hit C++ search. The second rebuilds the 9-hit table and proves the search result for that table in the Lean kernel. The last two run independent tests of the search and the anchor condition. The [computation record](research/verification/spectral.md) gives the exact scope. The arithmetic of both tables and the large search still require formal proofs.

## Exact maximizers

A length $N\ge8$ is a record when $Q_{24}(N)>Q_{24}(N-1)$. At such lengths the super-strong statement says that among progressions $a+qn$ with $q>0$ and $\gcd(a,q)$ squarefree, only $(q,a)=(24,1)$ attains $Q(N)$.

The seven-page paper assumes the absolute spectral height inequality for stable data and the isolated-layer estimate in [OpenAI, *Absolute spectral height inequalities on the projective line*](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf). Sections 2–3 specialize them to five successive square hits and bound the common difference. The small-length cases use [González-Jiménez and Xarles, Theorem 1(S) and (SS)](https://arxiv.org/pdf/1301.5122) through $N=52$.

For a shortest counterexample with $K$ square hits, Sections 4–5 rule out $K\ge249$ by a determinant argument. Section 6 counts the missed positions before each square. This selects nine hits with offsets $m_i\le12i$ for $13\le K\le21$ and 21 hits with $m_i\le101i$ for $22\le K\le248$. Both searches use the same rule for adding a hit.

[Preprint sources](preprint/) · [Lean libraries](lean/) · [Computations](research/) · [Research archive](research/ARCHIVE.md)

## Contributions and AI use

Alexey Kravatskiy posed the ordinary problem and suggested applying arithmetic tensor geometry to the strong problem. He also asked about uniqueness. OpenAI's Dot developed the original reduction to $abc$ and its Lean proof. Dot and ChatGPT Astra 6.3 Max developed the spectral reduction, prepared the text and code, ran the computations and formalized parts of the argument. Each paper gives its own acknowledgments.
