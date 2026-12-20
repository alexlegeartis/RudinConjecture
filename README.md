# Squares in arithmetic progressions

[Ordinary Rudin · PDF](preprint/rudin-abc/rudin-abc.pdf) · [Strong and super-strong Rudin · PDF](preprint/strong-rudin/strong-rudin.pdf) · [How to verify](#verification) · [Proof crosswalk](lean/StrongRudin/CROSSWALK.md) · [Three Lean inputs](lean/StrongRudin/README.md#remaining-inputs)

Let $Q(N)$ be the largest number of squares, including zero, in a nonconstant integer arithmetic progression of length $N$. Let $Q_{24}(N)$ count them in $1+24n$ for $0\le n<N$.

| Result | Statement | Proof status |
|---|---|---|
| [Ordinary Rudin](preprint/rudin-abc/) | $Q(N)=O(\sqrt N)$ | The paper reduces the bound to integer $abc$. A [separate Lean proof](lean/integration/Unconditional.lean) supplies this input from OpenAI's integer $abc$ theorem. |
| [Strong and super-strong Rudin](preprint/strong-rudin/) | $Q(N)=Q_{24}(N)$ for $N\ge6$, with uniqueness at records for $N\ge8$. | Computer-assisted proof assuming [OpenAI, Theorem 2.1 and Lemma 2.4](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf). The [Lean formalization](lean/StrongRudin/) is partial. |

The [joint Lean theorem](lean/StrongRudin/Main.lean) takes [three inputs](lean/StrongRudin/README.md#remaining-inputs). `FixedPivot.Estimates` supplies the spectral and finite-place estimates. `SmallCertificate` and `Certificate 20 101` cover the two finite searches.

Lean proves the [archimedean estimate](lean/StrongRudin/FixedPivot.lean), [window averaging and reduction of all eight small records](lean/StrongRudin/PivotAverages.lean), and [the determinant argument for $K\ge249$](lean/StrongRudin/ThreeColumn.lean). The kernel has checked the small search on supplied rows. The arithmetic of both tables and the large traversal still need formal proofs.

## Verification

From the repository root, follow the [Lean setup](lean/README.md) and [computation requirements](research/verification/spectral.md#reproduce).

```sh
# Build both libraries and audit their axioms
bash lean/tools/fetch-cache.sh
bash lean/tools/verify.sh --clean
bash lean/tools/verify-strong.sh

# Reproduce the scalar checks, four short masks and the 9-hit search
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

The first command for strong Rudin runs the 21-hit C++ search. The second rebuilds the small table and proves the four record and nine-hit results for those rows in the Lean kernel. The last two run independent tests of the search and the anchor condition. The [computation record](research/verification/spectral.md) gives the exact scope.

## Exact maximizers

A length $N\ge8$ is a record when $Q_{24}(N)>Q_{24}(N-1)$. At such lengths the super-strong statement says that among progressions $a+qn$ with $q>0$ and $\gcd(a,q)$ squarefree, only $(q,a)=(24,1)$ attains $Q(N)$.

The seven-page paper assumes the absolute spectral height inequality for stable data and the isolated-layer estimate in [OpenAI, *Absolute spectral height inequalities on the projective line*](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf). Sections 2–3 specialize them to five successive square hits and bound the common difference. [González-Jiménez and Xarles](https://arxiv.org/pdf/1301.5122) proved both assertions through length 52. Here the small table covers those lengths directly.

The last of five hits serves as pivot, so the proof can include the initial hit in the average. Sections 4–5 exclude $K\ge249$ hits. Section 6 uses one small table for $5\le K\le21$ and a second table for $22\le K\le248$.

[Preprint sources](preprint/) · [Lean libraries](lean/) · [Computations](research/) · [Research archive](research/ARCHIVE.md)

## Contributions and AI use

Alexey Kravatskiy posed the ordinary problem and suggested applying arithmetic tensor geometry to the strong problem. He also asked about uniqueness. OpenAI's Dot developed the original reduction to $abc$ and its Lean proof. Dot and ChatGPT Astra 6.3 Max developed the spectral reduction, prepared the text and code, ran the computations and formalized parts of the argument. Each paper gives its own acknowledgments.
