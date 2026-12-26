# Wang's boundary area conjecture in dimensions four through eight

Partial Lean 4 formalization accompanying Yuxuan Chen's manuscript
*A proposed proof of Wang's boundary area conjecture in dimensions four through eight*.

For a compact connected Riemannian manifold of dimension $n$ with nonnegative
Ricci curvature and outward boundary principal curvatures at least $k>0$,
the proposed bound is

$$k^{n-1}|\partial M| \leq |\mathbb{S}^{n-1}|.$$

The conjectured equality case is the closed Euclidean ball of radius $1/k$.

**The area and rigidity theorems in this repository are conditional.**
The proof that the geometric hypotheses of the manuscript supply all the
inputs to these Lean statements remains incomplete.

## Where to start

| File | Result | Scope |
| --- | --- | --- |
| [Eight.lean](BoundaryArea/Eight.lean) | `BoundaryArea.Eight.pair` | Scalar two-point estimate in dimension eight for positive half-length, endpoint cosines in $(0,1]$, and two arbitrary real parameters. |
| [Scaled.lean](BoundaryArea/Scaled.lean) | `BoundaryArea.Scaled.area4` through `area8` | Area estimate at scale $k$ and an equality characterization given explicit inputs. |
| [NoExtension.lean](BoundaryArea/NoExtension.lean) | `BoundaryArea.Four.no_extension4` | Four-dimensional result at unit scale with a Ricci sign condition and a boundary form bound. It also requires `MetricPaths` and `LocalConstruction` at each boundary point. |
| [Shooting.lean](BoundaryArea/Shooting.lean) | `BoundaryArea.Four.shooting4` | Results on minimizing rays and boundary exits. The two extra inputs above remain in the area theorem. |

The scaled theorems use data for the exit map, smoothing, Hessian comparison
and reconstruction of the equality case. Dimension eight also uses
`ReillyData`. Area is expressed in terms of Hausdorff measure. Identifying
the geometric measures and supplying the comparison data for every
manifold in the paper are among the remaining tasks. The equality
conclusion uses a distance isometry preserving the interior.

## Reproducing the checks

Use Lean **4.24.0** (via [elan](https://github.com/leanprover/elan)) and
Mathlib **v4.24.0**, as specified in the toolchain and Lake files.
Run these commands at the repository root with Python 3.8 or later.

```sh
python verify.py
lake update
lake exe cache get
python verify.py --rebuild
```

The first command needs only the Python standard library. It compares
312 proof modules and `GeometryAudit.lean` against the archived SHA-256
hashes, checks local import coverage, and validates the recorded axiom
reports for 1,011 declarations. It does not invoke Lean. The final command
runs the following steps and checks the fresh axiom reports.

```sh
lake build BoundaryArea
lake env lean GeometryAudit.lean
lake env lean --run ReplayGeometry.lean
```

For individual theorem types and the four-dimensional dependency trace,
run `lake env lean Statements.lean` and `lake env lean TraceFour.lean`
after the build. Most source comments are in Chinese.

[Archived axiom checks and hashes](geometry-verification.txt) ·
[Kernel replay log](kernel-replay.txt)

The recorded audit allows only `propext`, `Classical.choice` and
`Quot.sound`. The replay checks the local theorem declarations and their
dependency closure against the imported libraries. These checks address
the precise Lean statements, including all hypotheses. They do not certify
the informal proof or its correspondence with the formal statements.

## Provenance

I used OpenAI Codex to develop the Lean 4 code and to generate most of
the manuscript, substantial parts of the proposed proof and the Python
verification scripts.

To the best of my knowledge, no part of this work has been both
checked and understood by a human. The geometric comparison and the
equality argument remain unverified by a human. The computational
checks do not constitute human review.

The archived checks apply only to the Lean sources in this snapshot.
