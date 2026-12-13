---
title: "A Dimension-Free Critical Fractional Sobolev Inequality in l^p(L^p) on the Boolean Hypercube"
author: "Gemini Neon (xhigh) and Alex (asystemoffields)"
date: "2026-12"
license: "MIT"
lean_toolchain: "leanprover/lean4:v4.33.1"
external_hypotheses: 1
external_hypothesis_structures:
  - name: "DirectSumBMOInterpolationHyp"
    citations:
      - "Ferguson, Mei, Simanek, Adv. Math. 347 (2019), Theorem 3 & Lemma 11"
      - "Junge, Mei, Math. Ann. 352 (2012), Theorem 5.2(i)"
lean_modules:
  - Standalone/CriticalFractionalSobolev.lean
python_verifier: scripts/verify_constants.py
---

# A Dimension-Free Critical Fractional Sobolev Inequality in $\ell^p(L^p)$ on the Boolean Hypercube

> **Agent-Readable Summary:** Structured Markdown companion to `paper/main.tex` / `paper/main.pdf` with exact theorem statements, analytic bridge verification, and Lean 4 symbol anchors.

## Conventions

- Domain: $\{-1, 1\}^n$ with uniform probability measure $\mathbb{P}$.
- Walsh–Fourier: $\hat f(S) = \mathbb{E}[f\chi_S]$, $D_i f(x) = \frac{1}{2}(f(x) - f(x^{\oplus i})) = x_i \partial_i f(x_{-i})$.
- Number operator: $L f = \sum_S |S|\hat f(S)\chi_S$, $L_{-i} = \sum_{j \neq i} D_j$, $I(f) = \sum_{i=1}^n \mathbb{E}[(D_i f)^2]$.

## Main Theorems

### Theorem 1 — Critical Fractional Sobolev Inequality in $\ell^p(L^p)$
For every $q \in (2, \infty)$ with conjugate $p = q/(q-1) \in (1, 2)$, there exists a dimension-free constant $C_q < \infty$ such that for all $n \ge 1$ and $h, f : \{-1, 1\}^n \to \mathbb{R}$:
1. **Primal (`T_q_strong_type`, `CriticalFractionalSobolev.lean#L1117`):**
   $$\left(\sum_{i=1}^n \|D_i L^{-1/q} h\|_q^q\right)^{1/q} \le C_q \|h\|_q.$$
2. **Dual (`critical_fractional_sobolev`, `CriticalFractionalSobolev.lean#L1408`):**
   $$\|L^{1/p} f\|_p^p \le C_q^p \sum_{i=1}^n \|D_i f\|_p^p.$$
3. **Boolean (`boolean_critical_sobolev`, `CriticalFractionalSobolev.lean#L1426`):**
   For $f : \{-1, 1\}^n \to \{-1, 1\}$, $\|L^{1/p} f\|_p^p \le C_q^p I(f)$.

### Theorem 2 — Endpoints and Divergence Witnesses (Unconditional in Lean 4)
1. **$p = 1$ endpoint (`sobolev_endpoint_p1` #L1473, `boolean_endpoint_p1_eq` #L1483):** $\|Lf\|_1 \le \sum_i \|D_i f\|_1$, with exact equality $= I(f)$ on Boolean $f$.
2. **$q = 1$ divergence (`T1_majority_divergence` #L1520):** $\|T_1(\mathrm{Maj}_{2m+1})\|_{\ell^1(L^1)} \ge I(\mathrm{Maj}_{2m+1}) \ge \frac{1}{2}\sqrt{2m+1}$.
3. **$q > 2$ adjoint divergence (`adjoint_lq_divergence` #L1723):** On $u_i(x) = x_i$, $\|T_q^* u\|_q^q \ge n^{q/2 - 1}\sum_i \|u_i\|_q^q$.

## Analytic Interpolation Bridge (`DirectSumBMOInterpolationHyp`)

- On $\Omega_n = [n] \times \{-1,1\}^{n-1}$ with normalized probability measure $\tilde\mu = \frac{1}{n}\sum_i \delta_i \otimes \mathbb{P}_{n-1}$, the direct-sum semigroup $\mathcal{T}_s = \bigoplus_{i=1}^n e^{-s L_{-i}}$ is unital, symmetric Markov, and satisfies $\Gamma_2 \ge \Gamma \ge 0$.
- By Ferguson–Mei–Simanek (2019, Thm 3 & p. 434 Rota remark), $\mathcal{L} = \bigoplus_i L_{-i}$ has dimension-free $H^\infty(S_{3\pi/4})$-calculus on $\mathrm{BMO}(\sqrt{\mathcal{L}})$.
- By Junge–Mei (2012, Thm 5.2(i)), $[\mathrm{BMO}_0(\sqrt{\mathcal{L}}), L_0^2(\tilde\mu)]_{2/q} = L_0^q(\tilde\mu)$ with dimension-free constant.
- The $L^2(\tilde\mu)$ norm carries $n^{-1/2}$; raising to $\theta = 2/q$ produces $n^{-1/q}$, which cancels the $n^{1/q}$ conversion to $\ell^q(L^q)$ identically.

## Verification

```bash
./scripts/verify.sh
python3 scripts/verify_constants.py
```

## Workflow Disclosure

The proofs, Lean 4 formalizations, and companion scripts in this repository were developed more or less autonomously by Gemini Neon and Carbon in Antigravity, then verified in Lean 4 (`v4.33.1`). This is my attempt to orchestrate their presentation thoughtfully.
