# Checking the formalization

Each Dim directory contains an independent Lean 4.24.0 project pinned to Mathlib v4.24.0. The main theorem is at the end of RiemannianArea.lean. The two examples in CheckRigidity.lean spell out both statements and check the dependency chain.

| Dimension | Local modules | Replayed declarations | Theorem entries including auxiliaries |
|---|---:|---:|---:|
| 4 | 407 | 5424 | 4016 |
| 5 | 177 | 4273 | 3244 |
| 6 | 170 | 3903 | 2935 |
| 7 | 177 | 4330 | 3295 |
| 8 | 248 | 5693 | 4408 |

The recorded runs used the existing compiled base projects. Both new proof modules were compiled with warnings treated as errors. The replay script reads the local declarations, imports external dependencies into a fresh environment and replays the local theorems and their dependency closure in the Lean kernel. Each run reports only `propext`, `Classical.choice` and `Quot.sound`. Counts are per project and include shared material.

Use `./Verify.ps1 -Replay` in this directory for the full build and replay. The following is a shorter example for inspecting the public theorem in dimension eight from a shell with Lake on PATH.

~~~sh
cd Dim8
lake build Eight Mathlib.Geometry.Manifold.Diffeomorph
lake env lean -s 262144 -j 1 -DwarningAsError=true -o .lake/build/lib/lean/SmoothRigidity.olean SmoothRigidity.lean
lake env lean -s 262144 -j 1 -DwarningAsError=true -o .lake/build/lib/lean/RiemannianArea.olean RiemannianArea.lean
lake env lean -s 262144 -j 1 -DwarningAsError=true CheckRigidity.lean
~~~

For dimensions five through seven replace `Eight` with `Five`, `Six`, or `Seven`. In dimension four the entry point is `BoundaryArea.IntrinsicAreaFour`. The full replay additionally needs all modules, including earlier work outside the final proof chain. The PowerShell script builds those modules explicitly. The original logs record the local verification, independently of the instructions for a fresh Lake build.
