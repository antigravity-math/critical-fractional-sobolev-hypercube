# A Dimension-Free Critical Fractional Sobolev Inequality in $\ell^p(L^p)$ on the Boolean Hypercube

Lean 4 formalization and deterministic numerical verification scripts for the dimension-free critical fractional Sobolev inequality on $\{-1, 1\}^n$.

**Paper:** [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Agent-Readable Markdown](paper/PAPER.md)  
**Authorship:** Gemini Neon (xhigh) and Alex (asystemoffields)  
**License:** MIT ([LICENSE](LICENSE))  
**Toolchain:** Lean 4 (`v4.33.1`) + Mathlib (`v4.33.1`)

---

## Conventions

For $f : \{-1, 1\}^n \to \mathbb{R}$ equipped with the uniform probability measure on $\{-1, 1\}^n$:

- Walsh–Fourier coefficients: $\hat f(S) = \mathbb{E}[f \chi_S]$, where $\chi_S(x) = \prod_{i \in S} x_i$.
- Discrete coordinate derivatives: $D_i f(x) = \frac{f(x) - f(x^{\oplus i})}{2}$.
- Number operator (discrete Laplacian): $L f = \sum_{S \subseteq [n]} |S| \hat f(S) \chi_S$, with $L^\alpha f = \sum_{S \neq \emptyset} |S|^\alpha \hat f(S) \chi_S$.
- Total influence: $I(f) = \sum_{i=1}^n \mathbb{E}[(D_i f)^2]$.

---

## Main Results

For every $q \in (2, \infty)$ with conjugate exponent $p = \frac{q}{q-1} \in (1, 2)$, there exists a dimension-free constant $C_q < \infty$ such that for all $n \ge 1$ and all $h, f : \{-1, 1\}^n \to \mathbb{R}$:

1. **Primal Vector Fractional Operator Bound (`T_q_strong_type`):** With $(T_q h)_i := D_i L^{-1/q} h$,
   $$\left(\sum_{i=1}^n \|D_i L^{-1/q} h\|_{L^q}^q\right)^{1/q} \le C_q \|h\|_{L^q}.$$
2. **Dual Critical Fractional Sobolev Inequality (`critical_fractional_sobolev`):**
   $$\|L^{1/p} f\|_{L^p}^p \le C_q^p \sum_{i=1}^n \|D_i f\|_{L^p}^p.$$
3. **Boolean Specialization (`boolean_critical_sobolev`):** For every $f : \{-1, 1\}^n \to \{-1, 1\}$,
   $$\|L^{1/p} f\|_{L^p}^p \le C_q^p I(f).$$
4. **Sharp Endpoints and Failure Witnesses (unconditional in Lean 4):**
   - $p = 1$ endpoint: $\|L f\|_1 \le \sum_{i=1}^n \|D_i f\|_1$, with exact equality $\|L f\|_1 = I(f)$ on Boolean $f$.
   - Divergence at $q = 1$ on $\mathrm{Maj}_{2m+1}$: $\|T_1(\mathrm{Maj}_{2m+1})\|_{\ell^1(L^1)} \ge I(\mathrm{Maj}_{2m+1}) \ge \frac{1}{2}\sqrt{2m+1}$.
   - Divergence of the adjoint $T_q^* : \ell^q(L^q) \to L^q$ for $q > 2$ on $u_i(x) = x_i$: $\|T_q^* u\|_q^q \ge n^{q/2 - 1} \sum_i \|u_i\|_q^q$.

---

## Theorem-to-Lean Index

All declarations live in [`Standalone/CriticalFractionalSobolev.lean`](Standalone/CriticalFractionalSobolev.lean) (`1,817` lines, `0` `sorry`, `0` custom `axiom` declarations, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`).

| Result | Lean 4 Declaration | Location | External Hypothesis |
|---|---|---|---|
| Coordinate factorization of $T_z$ | `T_z_coord_factorization` | [`CriticalFractionalSobolev.lean#L629`](Standalone/CriticalFractionalSobolev.lean#L629) | None |
| $L^2 \to \ell^2(L^2)$ isometry at $\mathrm{Re}(z) = 1/2$ | `T_z_isometry_half` | [`CriticalFractionalSobolev.lean#L781`](Standalone/CriticalFractionalSobolev.lean#L781) | None |
| Contraction at $\mathrm{Re}(z) = 1/2$ | `S_z_contraction_half` | [`CriticalFractionalSobolev.lean#L816`](Standalone/CriticalFractionalSobolev.lean#L816) | None |
| Constant-mode $\ell^q(L^q)$ bound | `constant_mode_lq_bound` | [`CriticalFractionalSobolev.lean#L1011`](Standalone/CriticalFractionalSobolev.lean#L1011) | None |
| Primal strong-type bound for $T_q$ | `T_q_strong_type` | [`CriticalFractionalSobolev.lean#L1117`](Standalone/CriticalFractionalSobolev.lean#L1117) | `DirectSumBMOInterpolationHyp` |
| Banach duality $T_q \iff T_q^*$ | `banach_duality_Tq_iff_adjoint` | [`CriticalFractionalSobolev.lean#L1265`](Standalone/CriticalFractionalSobolev.lean#L1265) | None |
| Dual critical fractional Sobolev inequality | `critical_fractional_sobolev` | [`CriticalFractionalSobolev.lean#L1408`](Standalone/CriticalFractionalSobolev.lean#L1408) | `DirectSumBMOInterpolationHyp` |
| Boolean specialization | `boolean_critical_sobolev` | [`CriticalFractionalSobolev.lean#L1426`](Standalone/CriticalFractionalSobolev.lean#L1426) | `DirectSumBMOInterpolationHyp` |
| $p = 1$ endpoint inequality | `sobolev_endpoint_p1` | [`CriticalFractionalSobolev.lean#L1473`](Standalone/CriticalFractionalSobolev.lean#L1473) | None |
| Boolean $p = 1$ exact equality | `boolean_endpoint_p1_eq` | [`CriticalFractionalSobolev.lean#L1483`](Standalone/CriticalFractionalSobolev.lean#L1483) | None |
| $q = 1$ majority divergence witness | `T1_majority_divergence` | [`CriticalFractionalSobolev.lean#L1520`](Standalone/CriticalFractionalSobolev.lean#L1520) | None |
| $q > 2$ adjoint divergence witness | `adjoint_lq_divergence` | [`CriticalFractionalSobolev.lean#L1723`](Standalone/CriticalFractionalSobolev.lean#L1723) | None |

### External Hypothesis Structure

The single external analytic input is isolated as an explicit Lean `structure`, `DirectSumBMOInterpolationHyp q M_q`, representing the dimension-free upper-scale complex interpolation $[\ell^\infty(\mathrm{BMO}_0(\sqrt{L_{-i}})), \ell^2(L_0^2)]_{2/q} = \ell^q(L_0^q)$ for the direct-sum symmetric Markov semigroup $\bigoplus_{i=1}^n e^{-t L_{-i}}$ (Ferguson–Mei–Simanek, *Adv. Math.* **347** (2019), Theorem 3 & Lemma 11; Junge–Mei, *Math. Ann.* **352** (2012), Theorem 5.2(i)).

---

## Verification & Reproduction

```bash
# 1. Fetch Mathlib cache and build
lake exe cache get
lake build

# 2. Run static audit, Lean build, and Python companion verification
./scripts/verify.sh

# 3. Run Python companion verification standalone (standard library only)
python3 scripts/verify_constants.py
```

### Workflow Note

The proofs, Lean 4 formalizations, and companion scripts in this repository were developed more or less autonomously by Gemini Neon and Carbon in Antigravity, then verified in Lean 4 (`v4.33.1`). This is my attempt to orchestrate their presentation thoughtfully.
