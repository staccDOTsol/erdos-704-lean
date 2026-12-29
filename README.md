> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# erdos-704-lean

Zero-import Lean 4.37.1 formalization of the cube-colouring upper bound for Erdos Problem #704 (the higher-dimensional Hadwiger-Nelson chromatic number $\chi(G_n)$ of the unit distance graph on $\mathbb{R}^n$).

## Result

For every $n \ge 1$, the explicit $(\lfloor\sqrt{n}\rfloor + 2)^n$-colouring using half-open cubes of rational side length $\frac{\mathrm{gridNum}(n)}{\mathrm{gridDen}(n)}$ is proper on the unit distance graph:

$$\chi(G_n) \le (\lfloor\sqrt{n}\rfloor + 2)^n \le (2 + \sqrt{n})^n.$$

This is an independent zero-import core Lean `4.37.1` (`ArchField`) formalization of the textbook cube-colouring bound (`erdos_704.variants.cube_colouring` in `FormalConjectures/ErdosProblems/704.lean`). Prior art: `google-deepmind/formal-conjectures#8620` (`OPEN`, `l4rp7`, `2026-11-28`) already formalized `erdos_704.variants.cube_colouring` in Mathlib. The asymptotic existence of $\lim_{n \to \infty} \chi(G_n)^{1/n}$ remains open.

## Formalized Theorems (`Erdos704CubeColoring.lean`)

- **Toolchain:** Lean `4.37.1` (`-DautoImplicit=false`), zero imports (pure Lean core; no Mathlib or `Std`).
- **Axioms:** All `4/4` theorems depend strictly on `[propext, Classical.choice, Quot.sound]`. Zero `sorry`, zero custom axioms, zero `native_decide`.

Theorems:
1. `exists_cube_grid_ratio`: For all `n >= 1`, `gridNum n = 2 * (Nat.sqrt n + 1)` and `gridDen n = Nat.sqrt (n * gridNum n * gridNum n) + 1` satisfy `0 < gridNum n`, `0 < gridDen n`, `n * gridNum n^2 <= gridDen n^2`, and `gridDen n < (Nat.sqrt n + 1) * gridNum n`.
2. `erdos704_cube_coloring_proper`: Over any `ArchField` (covering `R` and `Q`), any two points `x, y : Fin n -> F.carrier` receiving the same `cubeColor` (mod `Nat.sqrt n + 2` per coordinate) satisfy `distSq F x y ≠ F.one` (strictly `< 1` if in the same cube, strictly `> 1` if in distinct cubes).
3. `erdos704_cube_coloring_bound`: `(coordColors n - 2)^2 <= n`, so `coordColors n <= 2 + sqrt(n)`.
4. `erdos704_cube_grid_samples`: Verified parameter ratios for `n = 1..4` (`4/5`, `4/6`, `4/7`, `6/13`) without `native_decide`.

## Verify Locally

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos704CubeColoring.lean
sha256sum -c SHA256SUMS.txt
```

## License

MIT. Author: [@staccoverflow](https://x.com/staccoverflow).
