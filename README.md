# Wang's boundary area conjecture in dimensions four through eight

Lean 4 proofs accompanying Yuxuan Chen's [Hexagon preprint 2612.08172](https://hexagonmath.org/2612.08172).

For each $n\in\{4,5,6,7,8\}$, let $(M^n,g)$ be a smooth, compact, connected Riemannian manifold with nonempty boundary. Assume $\operatorname{Ric}_g\ge 0$ and $\mathrm{II}\ge k g_{\partial M}$ for $k>0$, where $\mathrm{II}(u,v)=g(\nabla_u\nu,v)$ for the outward unit normal $\nu$. The formalized conclusion is

$$|\partial M|\leq \frac{|\mathbb S^{n-1}|}{k^{n-1}}.$$

Equality holds if and only if there is a smooth diffeomorphism $F$ from $M$ to the closed Euclidean ball of radius $1/k$ with $F^*g_{\rm Eucl}=g$. The pullback identity holds on the full tangent space at boundary points.

## Current proofs

The five projects in [Formalization](Formalization) are independent. In each project, the final theorem is `BoundaryArea.RiemannianArea.riemannian_boundary_area`. The companion theorem `BoundaryArea.RiemannianArea.boundary_area` also states distance preservation and identifies the image of the boundary with the sphere.

| Dimension | Theorem | Smoothness up to the boundary | Statement and axioms | Kernel replay |
|---|---|---|---|---|
| 4 | [Area and rigidity](Formalization/Dim4/RiemannianArea.lean) | [Proof](Formalization/Dim4/SmoothRigidity.lean) | [Check](Formalization/Dim4/CheckRigidity.lean) · [Log](Formalization/Dim4/rigidity-check.txt) | [Replay](Formalization/Dim4/ReplayRigidity.lean) · [Log](Formalization/Dim4/rigidity-replay.txt) |
| 5 | [Area and rigidity](Formalization/Dim5/RiemannianArea.lean) | [Proof](Formalization/Dim5/SmoothRigidity.lean) | [Check](Formalization/Dim5/CheckRigidity.lean) · [Log](Formalization/Dim5/rigidity-check.txt) | [Replay](Formalization/Dim5/ReplayRigidity.lean) · [Log](Formalization/Dim5/rigidity-replay.txt) |
| 6 | [Area and rigidity](Formalization/Dim6/RiemannianArea.lean) | [Proof](Formalization/Dim6/SmoothRigidity.lean) | [Check](Formalization/Dim6/CheckRigidity.lean) · [Log](Formalization/Dim6/rigidity-check.txt) | [Replay](Formalization/Dim6/ReplayRigidity.lean) · [Log](Formalization/Dim6/rigidity-replay.txt) |
| 7 | [Area and rigidity](Formalization/Dim7/RiemannianArea.lean) | [Proof](Formalization/Dim7/SmoothRigidity.lean) | [Check](Formalization/Dim7/CheckRigidity.lean) · [Log](Formalization/Dim7/rigidity-check.txt) | [Replay](Formalization/Dim7/ReplayRigidity.lean) · [Log](Formalization/Dim7/rigidity-replay.txt) |
| 8 | [Area and rigidity](Formalization/Dim8/RiemannianArea.lean) | [Proof](Formalization/Dim8/SmoothRigidity.lean) | [Check](Formalization/Dim8/CheckRigidity.lean) · [Log](Formalization/Dim8/rigidity-check.txt) | [Replay](Formalization/Dim8/ReplayRigidity.lean) · [Log](Formalization/Dim8/rigidity-replay.txt) |

The theorem statements derive the intrinsic distance from the Riemannian metric. They use normalized Hausdorff measure for area and write the Ricci and second fundamental form inequalities in coordinates. Each proof starts from the geometric assumptions stated above. The two maps in the diffeomorphism are smooth up to the boundary. Conversely, the pullback identity implies length preservation. Lifting straight segments from the convex ball gives distance preservation.

The scope is the area inequality and its Riemannian equality case. The code uses its own proof route. The checks do not establish every intermediate claim in the preprint, its quantitative deficit estimates, or a result in higher dimensions.

## Reproduce the checks

Use Lean 4.24.0, Mathlib v4.24.0 and PowerShell 7. From the repository root, run

~~~powershell
./Formalization/Verify.ps1 -FilesOnly
./Formalization/Verify.ps1 -Dimensions 8 -Replay
~~~

Omit `-Dimensions 8` to build and check all five projects. Lake fetches the pinned dependencies on first use. The separate directories reuse module names, so keep their Lean search paths separate. See [verification notes](Formalization/README.md) for the individual commands and the scope of the recorded checks.

## Version history

[Version 1](https://github.com/beigufengxue666-commits/wang-boundary-area-lean/tree/3f2fd75e4f9182f7297af2613eb759d08a540f8c) contained a partial formalization with conditional area theorems. The original root-level project and its logs remain available for readers of that version. Use the five projects above for the current results.

## Provenance

I used OpenAI Codex to develop the Lean 4 code and to generate most of
the manuscript, substantial parts of the proposed proof and the Python
verification scripts.

To the best of my knowledge, no part of this work has been both
checked and understood by a human. The geometric comparison and the
equality argument remain unverified by a human. The computational
checks do not constitute human review.
