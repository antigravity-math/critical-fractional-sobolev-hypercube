import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-!
# Dimension-Free Critical Fractional Sobolev Inequality on the Boolean Hypercube

This file formalizes the full finite-dimensional harmonic analysis and operator-theoretic
reduction of **Theorem 41** (Strong-Type `(q, q)` for `T_q = (D_1 L^{-1/q}, …, D_n L^{-1/q})`
and the Dimension-Free Critical Fractional Hypercube Sobolev Inequality):

For every `q ∈ (2, ∞)` with conjugate exponent `p = q / (q - 1) ∈ (1, 2)`, every `n ≥ 1`,
and every real-valued `f, h : {-1, 1}^n → ℝ`:
```
(∑_{i=1}^n ‖D_i L^{-1/q} h‖_q^q)^{1/q} ≤ C_q · ‖h‖_q,
‖L^{1/p} f‖_p^p ≤ C_q^p · ∑_{i=1}^n ‖D_i f‖_p^p,
```
and in particular for every Boolean function `f : {-1, 1}^n → {-1, 1}`:
```
‖L^{1/p} f‖_p^p ≤ C_q^p · I(f).
```

## Proved Internally (Zero External Hypotheses, Standard Axioms Only)
1. **Exact Coordinate Factorization (`T_z_coord_factorization`):**
   `(T_z h)_i(x) = x_i · ((1 + L_{-i})^{-z} (∂_i h))(x)` for all `z ∈ ℂ`, with `‖∂_i h‖_∞ ≤ ‖h‖_∞`.
2. **Exact `L^2 → ℓ^2(L^2)` Isometry at `Re(z) = 1/2` (`T_z_isometry_half`, `S_z_contraction_half`):**
   `∑_i E[‖(T_{1/2 + it} h)_i‖^2] = E[‖h‖^2]` for every mean-zero `h : Cube n → ℂ` and `t ∈ ℝ`.
3. **Constant-Mode Split (`constant_mode_lq_bound`):**
   `(∑_i |ĥ({i})|^q)^{1/q} ≤ ‖h‖_2 ≤ ‖h‖_q` for all `q ≥ 2`.
4. **Exact Banach Duality (`banach_duality_Tq_iff_adjoint`, `sobolev_of_Tq_bound`, `boolean_sobolev_of_Tq_bound`):**
   `‖T_q h‖_{ℓ^q(L^q)} ≤ C ‖h‖_q ↔ ‖T_q^* u‖_p^p ≤ C^p ∑_i ‖u_i‖_p^p`, implying the gradient
   Sobolev inequality `‖L^{1/p} f‖_p^p ≤ C^p ∑_i ‖D_i f‖_p^p` and Boolean `‖L^{1/p} f‖_p^p ≤ C^p I(f)`.
5. **Sharp Endpoint & Failure Witnesses (`sobolev_endpoint_p1`, `boolean_endpoint_p1_eq`,
   `T1_majority_divergence`, `adjoint_lq_divergence`):**
   Exact `p = 1` bound `‖L f‖_1 ≤ ∑_i ‖D_i f‖_1` (equality `= I(f)` on Boolean `f`), sharp
   `q = 1` divergence `‖T_1 (Maj_{2m+1})‖_{ℓ^1(L^1)} ≥ I(Maj_{2m+1}) ≥ √(2m+1)/2` on odd Majority,
   and `n^{q/2 - 1}` blowup of `T_q^* : ℓ^q(L^q) → L^q` for `q > 2` on `u_i(x) = x_i`.

## External Published Input (Explicit Hypothesis Structure — Zero `axiom` Declarations)
- `DirectSumBMOInterpolationHyp`: Isolates ONLY the dimension-free upper-scale complex
  interpolation `[ℓ^∞(BMO_0(√L_{-i})), ℓ^2(L_0^2)]_{2/q} = ℓ^q(L_0^q)` on the direct-sum
  symmetric Markov semigroup `⊕_{i=1}^n e^{-t L_{-i}}` (which satisfies Bakry–Émery `Γ_2 ≥ Γ ≥ 0`),
  combining:
  - T. Ferguson, T. Mei, B. Simanek, *`H^∞`-calculus for semigroup generators on BMO*,
    *Adv. Math.* **347** (2019), 408–441 (`arXiv:1701.06623`), **Theorem 3** (and Remark on Rota's
    dilation theorem, p. 434); and
  - M. Junge, T. Mei, *BMO spaces associated with semigroups of operators*,
    *Math. Ann.* **352** (2012), no. 3, 691–743 (`arXiv:1111.6194`), **Theorem 5.2(i)**
    (direct upper-scale interpolation `[BMO(√L), L_0^2]_θ = L_0^{2/(1-θ)}` — avoiding any
    appeal to `H^1–BMO` duality from FMS 2019).
-/

namespace Standalone.CriticalFractionalSobolev

open scoped BigOperators
open Finset

/-! ### Section 1: Boolean Hypercube, Walsh–Fourier Analysis (Real & Complex), and Operators -/

/-- The `n`-dimensional Boolean hypercube `{-1, 1}^n`, represented as `Fin n → Bool`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Sign bit `x_i ∈ {-1, 1}` as a real number. -/
def bitSign (b : Bool) : ℝ := if b then 1 else -1

/-- Sign bit `x_i ∈ {-1, 1}` as a complex number. -/
def bitSignC (b : Bool) : ℂ := if b then 1 else -1

/-- Real Walsh character `χ_S(x) = ∏_{i ∈ S} x_i`. -/
def chi {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, bitSign (x i)

/-- Complex Walsh character `χ_S(x) = ∏_{i ∈ S} x_i`. -/
def chiC {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℂ :=
  ∏ i ∈ S, bitSignC (x i)

/-- Uniform expectation on `Cube n` (real-valued). -/
noncomputable def expR {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, f x

/-- Uniform expectation on `Cube n` (complex-valued). -/
noncomputable def expC {n : ℕ} (f : Cube n → ℂ) : ℂ :=
  (((2 : ℝ) ^ n)⁻¹ : ℂ) * ∑ x : Cube n, f x

/-- Real Walsh–Fourier coefficient `f̂(S) = E_x[f(x) χ_S(x)]`. -/
noncomputable def fhat {n : ℕ} (f : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  expR fun x => f x * chi S x

/-- Complex Walsh–Fourier coefficient `ĥ(S) = E_x[h(x) χ_S(x)]`. -/
noncomputable def fhatC {n : ℕ} (h : Cube n → ℂ) (S : Finset (Fin n)) : ℂ :=
  expC fun x => h x * chiC S x

/-- Real `L^p` norm `‖f‖_p = (E_x[|f(x)|^p])^(1/p)` for `p > 0`. -/
noncomputable def lpNorm {n : ℕ} (p : ℝ) (f : Cube n → ℝ) : ℝ :=
  (expR fun x => |f x| ^ p) ^ (1 / p)

/-- Real `L^1` norm `‖f‖_1 = E_x[|f(x)|]`. -/
noncomputable def l1Norm {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  expR fun x => |f x|

/-- Real `L^2` norm `‖f‖_2 = √(E_x[f(x)^2])`. -/
noncomputable def l2Norm {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  Real.sqrt (expR fun x => (f x) ^ 2)

/-- Complex `L^∞` norm `‖h‖_∞ = max_x ‖h(x)‖`. -/
noncomputable def linfNormC {n : ℕ} (h : Cube n → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun x => ‖h x‖

/-- Boolean-valued predicate `f(x) ∈ {-1, 1}`. -/
def isBoolean {n : ℕ} (f : Cube n → ℝ) : Prop :=
  ∀ x : Cube n, f x = 1 ∨ f x = -1

/-- Flip coordinate `i` of `x : Cube n`. -/
def flipBit {n : ℕ} (x : Cube n) (i : Fin n) : Cube n :=
  Function.update x i (!x i)

/-- Coordinate derivative `D_i f(x) = (f(x) - f(x^{⊕ i})) / 2 = ∑_{S ∋ i} f̂(S) χ_S(x)` (real). -/
noncomputable def coordDeriv {n : ℕ} (i : Fin n) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  (f x - f (flipBit x i)) / 2

/-- Coordinate derivative `D_i h(x) = (h(x) - h(x^{⊕ i})) / 2` (complex). -/
noncomputable def coordDerivC {n : ℕ} (i : Fin n) (h : Cube n → ℂ) (x : Cube n) : ℂ :=
  (h x - h (flipBit x i)) / 2

/-- Reduced (fiber-independent) derivative `∂_i h(x) = (h(x^{i→1}) - h(x^{i→-1})) / 2` (real). -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  (f (Function.update x i true) - f (Function.update x i false)) / 2

/-- Reduced (fiber-independent) derivative `∂_i h(x) = (h(x^{i→1}) - h(x^{i→-1})) / 2` (complex). -/
noncomputable def partialDerivC {n : ℕ} (i : Fin n) (h : Cube n → ℂ) (x : Cube n) : ℂ :=
  (h (Function.update x i true) - h (Function.update x i false)) / 2

/-- Mean-zero projection `(∂_i h)^∘ = ∂_i h - E[∂_i h]` (real). -/
noncomputable def partialDerivMeanZero {n : ℕ} (i : Fin n) (h : Cube n → ℝ) (x : Cube n) : ℝ :=
  partialDeriv i h x - fhat h {i}

/-- Mean-zero projection `(∂_i h)^∘ = ∂_i h - E[∂_i h]` (complex). -/
noncomputable def partialDerivMeanZeroC {n : ℕ} (i : Fin n) (h : Cube n → ℂ) (x : Cube n) : ℂ :=
  partialDerivC i h x - fhatC h {i}

/-- Hypercube number operator `(L f)(x) = ∑_S |S| f̂(S) χ_S(x)` (real). -/
noncomputable def numberOp {n : ℕ} (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ S : Finset (Fin n), (S.card : ℝ) * fhat f S * chi S x

/-- Fractional power `(L^α f)(x) = ∑_{S ≠ ∅} |S|^α f̂(S) χ_S(x)` (real `α : ℝ`). -/
noncomputable def numberOpPow {n : ℕ} (α : ℝ) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ S : Finset (Fin n), (if S = ∅ then 0 else (S.card : ℝ) ^ α) * fhat f S * chi S x

/-- Complex fractional power `(L^z h)(x) = ∑_{S ≠ ∅} |S|^z ĥ(S) χ_S(x)` (`z : ℂ`). -/
noncomputable def numberOpPowC {n : ℕ} (z : ℂ) (h : Cube n → ℂ) (x : Cube n) : ℂ :=
  ∑ S : Finset (Fin n), (if S = ∅ then 0 else ((S.card : ℝ) : ℂ) ^ z) * fhatC h S * chiC S x

/-- Shifted subcube operator `((1 + L_{-i})^{-z} g)(x) = ∑_{T ∌ i} (1 + |T|)^{-z} ĝ(T) χ_T(x)` (complex). -/
noncomputable def shiftedSubcubePowC {n : ℕ} (i : Fin n) (z : ℂ) (g : Cube n → ℂ) (x : Cube n) : ℂ :=
  ∑ T : Finset (Fin n),
    (if i ∈ T then 0 else (((1 + (T.card : ℝ)) : ℝ) : ℂ) ^ (-z)) * fhatC g T * chiC T x

/-- Shifted subcube operator `((1 + L_{-i})^{-α} g)(x) = ∑_{T ∌ i} (1 + |T|)^{-α} ĝ(T) χ_T(x)` (real). -/
noncomputable def shiftedSubcubePow {n : ℕ} (i : Fin n) (α : ℝ) (g : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ T : Finset (Fin n),
    (if i ∈ T then 0 else (1 + (T.card : ℝ)) ^ (-α)) * fhat g T * chi T x

/-- Analytic vector Riesz family `(T_z h)_i := D_i L^{-z} h` (complex `z : ℂ`). -/
noncomputable def opTzC {n : ℕ} (z : ℂ) (h : Cube n → ℂ) (i : Fin n) : Cube n → ℂ :=
  coordDerivC i (numberOpPowC (-z) h)

/-- Mean-zero coordinate family `(S_z h)_i(x) := x_i · ((1 + L_{-i})^{-z} (∂_i h)^∘)(x)` (complex). -/
noncomputable def opSzC {n : ℕ} (z : ℂ) (h : Cube n → ℂ) (i : Fin n) (x : Cube n) : ℂ :=
  bitSignC (x i) * shiftedSubcubePowC i z (partialDerivMeanZeroC i h) x

/-- Real vector operator `(T_q h)_i := D_i L^{-1/q} h`. -/
noncomputable def opTq {n : ℕ} (q : ℝ) (h : Cube n → ℝ) (i : Fin n) : Cube n → ℝ :=
  coordDeriv i (numberOpPow (-(1 / q)) h)

/-- Mean-zero coordinate operator `(S_q h)_i(x) := x_i · ((1 + L_{-i})^{-1/q} (∂_i h)^∘)(x)`. -/
noncomputable def opSq {n : ℕ} (q : ℝ) (h : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  bitSign (x i) * shiftedSubcubePow i (1 / q) (partialDerivMeanZero i h) x

/-- Adjoint vector operator `(T_q^* u)(x) := ∑_i (L^{-1/q} D_i u_i)(x)`. -/
noncomputable def opTqAdj {n : ℕ} (q : ℝ) (u : Fin n → Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ i : Fin n, numberOpPow (-(1 / q)) (coordDeriv i (u i)) x

/-- Vector `ℓ^r([n]; L^r(Cube n))` norm `‖v‖_{ℓ^r(L^r)} = (∑_i E_x[|v_i(x)|^r])^(1/r)`. -/
noncomputable def vecLpNorm {n : ℕ} (r : ℝ) (v : Fin n → Cube n → ℝ) : ℝ :=
  (∑ i : Fin n, expR fun x => |v i x| ^ r) ^ (1 / r)

/-- Total Fourier influence `I(f) = ∑_S |S| f̂(S)^2`. -/
noncomputable def totalInfluence {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), (S.card : ℝ) * (fhat f S) ^ 2

/-! ### Section 2: Elementary Fourier Identities (Real & Complex) -/

private lemma bitSign_sq (b : Bool) : bitSign b * bitSign b = 1 := by cases b <;> simp [bitSign]
private lemma bitSignC_sq (b : Bool) : bitSignC b * bitSignC b = 1 := by cases b <;> simp [bitSignC]

private lemma chiC_eq_ofReal {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    chiC S x = ((chi S x : ℝ) : ℂ) := by
  unfold chiC chi
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> simp [bitSign, bitSignC]

private lemma chi_sq {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : chi S x * chi S x = 1 := by
  unfold chi; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => bitSign_sq (x i)

private lemma chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) (x : Cube n) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  unfold chi
  have h1 : ∏ i ∈ S, bitSign (x i) = (∏ i ∈ S \ T, bitSign (x i)) * (∏ i ∈ S ∩ T, bitSign (x i)) := by
    rw [← Finset.prod_union (disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have h2 : ∏ i ∈ T, bitSign (x i) = (∏ i ∈ T \ S, bitSign (x i)) * (∏ i ∈ S ∩ T, bitSign (x i)) := by
    rw [Finset.inter_comm, ← Finset.prod_union (disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
  rw [h1, h2]
  have hsq : (∏ i ∈ S ∩ T, bitSign (x i)) * (∏ i ∈ S ∩ T, bitSign (x i)) = 1 := chi_sq (S ∩ T) x
  have hsd : symmDiff S T = (S \ T) ∪ (T \ S) := rfl
  rw [hsd, Finset.prod_union disjoint_sdiff_sdiff]
  calc (∏ i ∈ S \ T, bitSign (x i)) * (∏ i ∈ S ∩ T, bitSign (x i)) *
        ((∏ i ∈ T \ S, bitSign (x i)) * (∏ i ∈ S ∩ T, bitSign (x i)))
      = (∏ i ∈ S \ T, bitSign (x i)) * (∏ i ∈ T \ S, bitSign (x i)) *
        ((∏ i ∈ S ∩ T, bitSign (x i)) * (∏ i ∈ S ∩ T, bitSign (x i))) := by ring
    _ = _ := by rw [hsq, mul_one]

private lemma expR_const {n : ℕ} (c : ℝ) : expR (n := n) (fun _ => c) = c := by
  unfold expR
  simp [Fintype.card_bool, Fintype.card_fin]

private lemma expR_abs_rpow_nonneg {n : ℕ} (p : ℝ) (f : Cube n → ℝ) :
    0 ≤ expR (fun x => |f x| ^ p) := by
  unfold expR
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)

private lemma expR_smul {n : ℕ} (c : ℝ) (f : Cube n → ℝ) :
    expR (fun x => c * f x) = c * expR f := by
  unfold expR; rw [← Finset.mul_sum]; ring

private lemma expR_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Cube n → ℝ) :
    expR (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expR (f i) := by
  unfold expR; rw [Finset.sum_comm, Finset.mul_sum]

private lemma expC_smul {n : ℕ} (c : ℂ) (f : Cube n → ℂ) :
    expC (fun x => c * f x) = c * expC f := by
  unfold expC; rw [← Finset.mul_sum]; ring

private lemma expC_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Cube n → ℂ) :
    expC (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expC (f i) := by
  unfold expC; rw [Finset.sum_comm, Finset.mul_sum]

private lemma expR_chi {n : ℕ} (S : Finset (Fin n)) :
    expR (chi S) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS
    have h1 : chi (∅ : Finset (Fin n)) = fun _ => 1 := by funext x; unfold chi; simp
    rw [if_pos rfl, h1, expR_const]
  · rw [if_neg hS]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    unfold expR
    let fl : Cube n ≃ Cube n :=
      { toFun := fun x => flipBit x i
        invFun := fun x => flipBit x i
        left_inv := fun x => by
          funext j; unfold flipBit
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        right_inv := fun x => by
          funext j; unfold flipBit
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj] }
    have hneg : ∀ x : Cube n, chi S (fl x) = -chi S x := by
      intro x; unfold chi
      rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
      have hrest : ∏ j ∈ S.erase i, bitSign (fl x j) = ∏ j ∈ S.erase i, bitSign (x j) :=
        Finset.prod_congr rfl fun j hj => by
          have hne : j ≠ i := (mem_erase.mp hj).1
          simp [fl, flipBit, hne]
      rw [hrest]
      have hhead : bitSign (fl x i) = -bitSign (x i) := by
        cases hx : x i <;> simp [fl, flipBit, hx, bitSign]
      rw [hhead]; ring
    have hsum_neg : ∑ x : Cube n, chi S x = ∑ x : Cube n, -chi S x := by
      calc ∑ x : Cube n, chi S x = ∑ x : Cube n, chi S (fl x) := (Fintype.sum_equiv fl _ _ fun _ => rfl).symm
        _ = ∑ x : Cube n, -chi S x := Finset.sum_congr rfl fun x _ => hneg x
    rw [Finset.sum_neg_distrib] at hsum_neg
    have h0 : ∑ x : Cube n, chi S x = 0 := by linarith
    rw [h0, mul_zero]

private lemma chi_orthog {n : ℕ} (S T : Finset (Fin n)) :
    expR (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  have h : (fun x => chi S x * chi T x) = chi (symmDiff S T) := funext (chi_mul_chi S T)
  simp only [h, expR_chi, Finset.symmDiff_eq_empty]

private lemma chiC_orthog {n : ℕ} (S T : Finset (Fin n)) :
    expC (fun x => chiC S x * chiC T x) = if S = T then 1 else 0 := by
  have hrew : expC (fun x => chiC S x * chiC T x) = ((expR (fun x => chi S x * chi T x) : ℝ) : ℂ) := by
    unfold expC expR; push_cast
    congr 1; refine Finset.sum_congr rfl fun x _ => by rw [chiC_eq_ofReal, chiC_eq_ofReal]
  rw [hrew, chi_orthog]; split_ifs <;> simp

private lemma fourier_inv_R {n : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    f x = ∑ S : Finset (Fin n), fhat f S * chi S x := by
  unfold fhat expR
  have hrew :
      ∑ S : Finset (Fin n), (((2 : ℝ) ^ n)⁻¹ * ∑ y : Cube n, f y * chi S y) * chi S x =
      ((2 : ℝ) ^ n)⁻¹ * ∑ y : Cube n, f y * ∑ S : Finset (Fin n), chi S y * chi S x := by
    calc _ = ((2 : ℝ) ^ n)⁻¹ * ∑ S : Finset (Fin n), ∑ y : Cube n, f y * (chi S y * chi S x) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
          rw [mul_assoc, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun y _ => by ring
      _ = ((2 : ℝ) ^ n)⁻¹ * ∑ y : Cube n, ∑ S : Finset (Fin n), f y * (chi S y * chi S x) := by
          rw [Finset.sum_comm]
      _ = _ := by congr 1; refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  rw [hrew]
  have hdelta : ∀ y : Cube n, ∑ S : Finset (Fin n), chi S y * chi S x = if y = x then (2 : ℝ) ^ n else 0 := by
    intro y
    have hprod : ∑ S : Finset (Fin n), chi S y * chi S x =
        ∏ i : Fin n, (1 + bitSign (y i) * bitSign (x i)) := by
      have h := Finset.prod_add (s := (Finset.univ : Finset (Fin n)))
        (f := fun _ => (1 : ℝ)) (g := fun i => bitSign (y i) * bitSign (x i))
      rw [h]
      have hpow : (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset := by ext S; simp
      rw [hpow]
      refine Finset.sum_nbij' (fun S => Finset.univ \ S) (fun S => Finset.univ \ S) ?_ ?_ ?_ ?_ ?_
      · intro S _; simp
      · intro S _; simp
      · intro S _; ext i; simp
      · intro S _; ext i; simp
      · intro S _
        have hc : Finset.univ \ (Finset.univ \ S) = S := by ext i; simp
        rw [hc, Finset.prod_const_one, one_mul, Finset.prod_mul_distrib]; rfl
    rw [hprod]
    by_cases hyx : y = x
    · subst hyx; rw [if_pos rfl]
      have h2 : ∀ i : Fin n, 1 + bitSign (y i) * bitSign (y i) = 2 := fun i => by
        rw [bitSign_sq]; norm_num
      simp [h2]
    · rw [if_neg hyx]
      have hex : ∃ i : Fin n, y i ≠ x i := by by_contra hall; push Not at hall; exact hyx (funext hall)
      rcases hex with ⟨i, hi⟩
      refine Finset.prod_eq_zero (mem_univ i) ?_
      cases h1 : y i <;> cases h2 : x i <;> simp_all [bitSign]
  simp_rw [hdelta]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2]
  · intro y _ hyx; simp [hyx]
  · intro h; exact absurd (mem_univ x) h

private lemma fhatC_re {n : ℕ} (h : Cube n → ℂ) (S : Finset (Fin n)) :
    (fhatC h S).re = fhat (fun y => (h y).re) S := by
  unfold fhatC fhat expC expR
  have h2n : ((((2 : ℝ) : ℂ) ^ n)⁻¹) = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h2n]
  simp only [chiC_eq_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero, Complex.re_sum]

private lemma fhatC_im {n : ℕ} (h : Cube n → ℂ) (S : Finset (Fin n)) :
    (fhatC h S).im = fhat (fun y => (h y).im) S := by
  unfold fhatC fhat expC expR
  have h2n : ((((2 : ℝ) : ℂ) ^ n)⁻¹) = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h2n]
  simp only [chiC_eq_ofReal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, add_zero, zero_add, Complex.im_sum]

private lemma fourier_inv_C {n : ℕ} (h : Cube n → ℂ) (x : Cube n) :
    h x = ∑ S : Finset (Fin n), fhatC h S * chiC S x := by
  have hre := fourier_inv_R (fun y => (h y).re) x
  have him := fourier_inv_R (fun y => (h y).im) x
  apply Complex.ext
  · simp only [Complex.re_sum, chiC_eq_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, fhatC_re]
    exact hre
  · simp only [Complex.im_sum, chiC_eq_ofReal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, fhatC_im]
    exact him

private lemma plancherel_R {n : ℕ} (f g : Cube n → ℝ) :
    expR (fun x => f x * g x) = ∑ S : Finset (Fin n), fhat f S * fhat g S := by
  have hrew : (fun x => f x * g x) =
      fun x => ∑ S : Finset (Fin n), ∑ T : Finset (Fin n), (fhat f S * fhat g T) * (chi S x * chi T x) := by
    funext x; conv_lhs => rw [fourier_inv_R f x, fourier_inv_R g x]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by ring
  rw [hrew, expR_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [expR_sum]
  have hinner : ∀ T, expR (fun x => (fhat f S * fhat g T) * (chi S x * chi T x)) =
      if S = T then fhat f S * fhat g T else 0 := fun T => by
    rw [expR_smul, chi_orthog]; split_ifs <;> ring
  simp_rw [hinner]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS; rw [if_neg (Ne.symm hTS)]
  · intro h; exact absurd (mem_univ S) h

private lemma parseval_R {n : ℕ} (f : Cube n → ℝ) :
    expR (fun x => (f x) ^ 2) = ∑ S : Finset (Fin n), (fhat f S) ^ 2 := by
  simpa only [sq] using plancherel_R f f

private lemma parseval_C {n : ℕ} (h : Cube n → ℂ) :
    expR (fun x => ‖h x‖ ^ 2) = ∑ S : Finset (Fin n), ‖fhatC h S‖ ^ 2 := by
  have hre := parseval_R (fun x => (h x).re)
  have him := parseval_R (fun x => (h x).im)
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp_rw [hnorm_sq, fhatC_re, fhatC_im]
  have hadd : expR (fun x => (h x).re ^ 2 + (h x).im ^ 2) =
      expR (fun x => (h x).re ^ 2) + expR (fun x => (h x).im ^ 2) := by
    unfold expR; rw [Finset.sum_add_distrib, mul_add]
  rw [hadd, hre, him, ← Finset.sum_add_distrib]

private lemma fhat_linear_comb {n : ℕ} (c : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    fhat (fun x => ∑ T : Finset (Fin n), c T * chi T x) S = c S := by
  unfold fhat
  have hrew : (fun x => (∑ T : Finset (Fin n), c T * chi T x) * chi S x) =
      fun x => ∑ T : Finset (Fin n), c T * (chi T x * chi S x) := by
    funext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun T _ => by ring
  rw [hrew, expR_sum]
  have hinner : ∀ T, expR (fun x => c T * (chi T x * chi S x)) = if T = S then c T else 0 := fun T => by
    rw [expR_smul, chi_orthog]; split_ifs <;> ring
  simp_rw [hinner]; simp

private lemma fhatC_linear_comb {n : ℕ} (c : Finset (Fin n) → ℂ) (S : Finset (Fin n)) :
    fhatC (fun x => ∑ T : Finset (Fin n), c T * chiC T x) S = c S := by
  unfold fhatC
  have hrew : (fun x => (∑ T : Finset (Fin n), c T * chiC T x) * chiC S x) =
      fun x => ∑ T : Finset (Fin n), c T * (chiC T x * chiC S x) := by
    funext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun T _ => by ring
  rw [hrew, expC_sum]
  have hinner : ∀ T, expC (fun x => c T * (chiC T x * chiC S x)) = if T = S then c T else 0 := fun T => by
    rw [expC_smul, chiC_orthog]; split_ifs <;> ring
  simp_rw [hinner]; simp

private lemma fhat_coordDeriv {n : ℕ} (i : Fin n) (f : Cube n → ℝ) (S : Finset (Fin n)) :
    fhat (coordDeriv i f) S = if i ∈ S then fhat f S else 0 := by
  have hpt : coordDeriv i f = fun x => ∑ T : Finset (Fin n), (if i ∈ T then fhat f T else 0) * chi T x := by
    funext x; unfold coordDeriv
    conv_lhs => rw [fourier_inv_R f x, fourier_inv_R f (flipBit x i)]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hiT : i ∈ T
    · rw [if_pos hiT]
      have hneg : chi T (flipBit x i) = -chi T x := by
        unfold chi
        rw [← Finset.mul_prod_erase T _ hiT, ← Finset.mul_prod_erase T _ hiT]
        have hrest : ∏ j ∈ T.erase i, bitSign (flipBit x i j) = ∏ j ∈ T.erase i, bitSign (x j) :=
          Finset.prod_congr rfl fun j hj => by simp [flipBit, (mem_erase.mp hj).1]
        rw [hrest]
        have hhead : bitSign (flipBit x i i) = -bitSign (x i) := by
          simp only [flipBit, Function.update_self]; cases x i <;> simp [bitSign]
        rw [hhead]; ring
      rw [hneg]; ring
    · rw [if_neg hiT]
      have heq : chi T (flipBit x i) = chi T x := by
        unfold chi; refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ i := fun h => hiT (h ▸ hj)
        simp [flipBit, hne]
      rw [heq]; ring
  rw [hpt]; exact fhat_linear_comb _ S

private lemma fhatC_coordDerivC {n : ℕ} (i : Fin n) (h : Cube n → ℂ) (S : Finset (Fin n)) :
    fhatC (coordDerivC i h) S = if i ∈ S then fhatC h S else 0 := by
  have hpt : coordDerivC i h = fun x => ∑ T : Finset (Fin n), (if i ∈ T then fhatC h T else 0) * chiC T x := by
    funext x; unfold coordDerivC
    conv_lhs => rw [fourier_inv_C h x, fourier_inv_C h (flipBit x i)]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hiT : i ∈ T
    · rw [if_pos hiT]
      have hneg : chiC T (flipBit x i) = -chiC T x := by
        unfold chiC
        rw [← Finset.mul_prod_erase T _ hiT, ← Finset.mul_prod_erase T _ hiT]
        have hrest : ∏ j ∈ T.erase i, bitSignC (flipBit x i j) = ∏ j ∈ T.erase i, bitSignC (x j) :=
          Finset.prod_congr rfl fun j hj => by simp [flipBit, (mem_erase.mp hj).1]
        rw [hrest]
        have hhead : bitSignC (flipBit x i i) = -bitSignC (x i) := by
          simp only [flipBit, Function.update_self]; cases x i <;> simp [bitSignC]
        rw [hhead]; ring
      rw [hneg]; ring
    · rw [if_neg hiT]
      have heq : chiC T (flipBit x i) = chiC T x := by
        unfold chiC; refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ i := fun h => hiT (h ▸ hj)
        simp [flipBit, hne]
      rw [heq]; ring
  rw [hpt]; exact fhatC_linear_comb _ S

private lemma fhat_partialDeriv {n : ℕ} (i : Fin n) (f : Cube n → ℝ) (T : Finset (Fin n)) :
    fhat (partialDeriv i f) T = if i ∈ T then 0 else fhat f (insert i T) := by
  have hrel : ∀ x : Cube n, coordDeriv i f x = bitSign (x i) * partialDeriv i f x := by
    intro x; unfold coordDeriv partialDeriv flipBit
    cases hxi : x i
    · have h1 : Function.update x i false = x := by
        funext j; by_cases hj : j = i
        · subst hj; simp [hxi]
        · simp [hj]
      simp [h1, bitSign]; ring
    · have h1 : Function.update x i true = x := by
        funext j; by_cases hj : j = i
        · subst hj; simp [hxi]
        · simp [hj]
      simp [h1, bitSign]
  have hpt : partialDeriv i f = fun x =>
      ∑ U : Finset (Fin n), (if i ∈ U then 0 else fhat f (insert i U)) * chi U x := by
    funext x
    have hmul : partialDeriv i f x = bitSign (x i) * coordDeriv i f x := by
      rw [hrel x, ← mul_assoc, bitSign_sq, one_mul]
    rw [hmul, fourier_inv_R (coordDeriv i f) x, Finset.mul_sum]
    have hrew1 :
        ∑ S : Finset (Fin n), bitSign (x i) * (fhat (coordDeriv i f) S * chi S x) =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => i ∈ S),
          fhat f S * chi (S.erase i) x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [fhat_coordDeriv]
      split_ifs with hiS
      · unfold chi
        rw [← Finset.mul_prod_erase S _ hiS]
        calc bitSign (x i) * (fhat f S * (bitSign (x i) * ∏ j ∈ S.erase i, bitSign (x j)))
            = fhat f S * ((bitSign (x i) * bitSign (x i)) * ∏ j ∈ S.erase i, bitSign (x j)) := by ring
          _ = fhat f S * ∏ j ∈ S.erase i, bitSign (x j) := by rw [bitSign_sq, one_mul]
      · ring
    rw [hrew1]
    have hrew2 :
        ∑ U : Finset (Fin n), (if i ∈ U then 0 else fhat f (insert i U)) * chi U x =
        ∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U => i ∉ U),
          fhat f (insert i U) * chi U x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun U _ => by split_ifs <;> ring
    rw [hrew2]
    refine Finset.sum_nbij' (fun S => S.erase i) (fun U => insert i U) ?_ ?_ ?_ ?_ ?_
    · intro S _; simp
    · intro U _; simp
    · intro S hS; exact insert_erase (mem_filter.mp hS).2
    · intro U hU; exact erase_insert (mem_filter.mp hU).2
    · intro S hS; rw [insert_erase (mem_filter.mp hS).2]
  rw [hpt]; exact fhat_linear_comb _ T

private lemma fhatC_partialDerivC {n : ℕ} (i : Fin n) (h : Cube n → ℂ) (T : Finset (Fin n)) :
    fhatC (partialDerivC i h) T = if i ∈ T then 0 else fhatC h (insert i T) := by
  have hrel : ∀ x : Cube n, coordDerivC i h x = bitSignC (x i) * partialDerivC i h x := by
    intro x; unfold coordDerivC partialDerivC flipBit
    cases hxi : x i
    · have h1 : Function.update x i false = x := by
        funext j; by_cases hj : j = i
        · subst hj; simp [hxi]
        · simp [hj]
      simp [h1, bitSignC]; ring
    · have h1 : Function.update x i true = x := by
        funext j; by_cases hj : j = i
        · subst hj; simp [hxi]
        · simp [hj]
      simp [h1, bitSignC]
  have hpt : partialDerivC i h = fun x =>
      ∑ U : Finset (Fin n), (if i ∈ U then 0 else fhatC h (insert i U)) * chiC U x := by
    funext x
    have hmul : partialDerivC i h x = bitSignC (x i) * coordDerivC i h x := by
      rw [hrel x, ← mul_assoc, bitSignC_sq, one_mul]
    rw [hmul, fourier_inv_C (coordDerivC i h) x, Finset.mul_sum]
    have hrew1 :
        ∑ S : Finset (Fin n), bitSignC (x i) * (fhatC (coordDerivC i h) S * chiC S x) =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => i ∈ S),
          fhatC h S * chiC (S.erase i) x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [fhatC_coordDerivC]
      split_ifs with hiS
      · unfold chiC
        rw [← Finset.mul_prod_erase S _ hiS]
        calc bitSignC (x i) * (fhatC h S * (bitSignC (x i) * ∏ j ∈ S.erase i, bitSignC (x j)))
            = fhatC h S * ((bitSignC (x i) * bitSignC (x i)) * ∏ j ∈ S.erase i, bitSignC (x j)) := by ring
          _ = fhatC h S * ∏ j ∈ S.erase i, bitSignC (x j) := by rw [bitSignC_sq, one_mul]
      · ring
    rw [hrew1]
    have hrew2 :
        ∑ U : Finset (Fin n), (if i ∈ U then 0 else fhatC h (insert i U)) * chiC U x =
        ∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U => i ∉ U),
          fhatC h (insert i U) * chiC U x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun U _ => by split_ifs <;> ring
    rw [hrew2]
    refine Finset.sum_nbij' (fun S => S.erase i) (fun U => insert i U) ?_ ?_ ?_ ?_ ?_
    · intro S _; simp
    · intro U _; simp
    · intro S hS; exact insert_erase (mem_filter.mp hS).2
    · intro U hU; exact erase_insert (mem_filter.mp hU).2
    · intro S hS; rw [insert_erase (mem_filter.mp hS).2]
  rw [hpt]; exact fhatC_linear_comb _ T

private lemma fhat_numberOpPow {n : ℕ} (α : ℝ) (f : Cube n → ℝ) (S : Finset (Fin n)) :
    fhat (numberOpPow α f) S = (if S = ∅ then 0 else (S.card : ℝ) ^ α) * fhat f S := by
  unfold numberOpPow; exact fhat_linear_comb _ S

private lemma fhatC_numberOpPowC {n : ℕ} (z : ℂ) (h : Cube n → ℂ) (S : Finset (Fin n)) :
    fhatC (numberOpPowC z h) S = (if S = ∅ then 0 else ((S.card : ℝ) : ℂ) ^ z) * fhatC h S := by
  unfold numberOpPowC; exact fhatC_linear_comb _ S

/-! ### Section 3: Step 1 (Exact Coordinate Factorization) & Step 2 (`Re(z) = 1/2` Isometry) -/

/-- **Step 1a (`L^∞` Contraction of `∂_i`):** `‖∂_i h‖_∞ ≤ ‖h‖_∞` for all `h : Cube n → ℂ`. -/
theorem linfNormC_partialDerivC_le {n : ℕ} (i : Fin n) (h : Cube n → ℂ) :
    linfNormC (partialDerivC i h) ≤ linfNormC h := by
  unfold linfNormC
  rw [Finset.sup'_le_iff]
  intro x _
  unfold partialDerivC
  have h1 : ‖h (Function.update x i true)‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun y => ‖h y‖) :=
    Finset.le_sup' (fun y => ‖h y‖) (mem_univ _)
  have h2 : ‖h (Function.update x i false)‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun y => ‖h y‖) :=
    Finset.le_sup' (fun y => ‖h y‖) (mem_univ _)
  calc ‖(h (Function.update x i true) - h (Function.update x i false)) / 2‖
      = ‖h (Function.update x i true) - h (Function.update x i false)‖ / 2 := by
        rw [norm_div]; simp
    _ ≤ (‖h (Function.update x i true)‖ + ‖h (Function.update x i false)‖) / 2 := by
        linarith [norm_sub_le (h (Function.update x i true)) (h (Function.update x i false))]
    _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun y => ‖h y‖) := by linarith

/-- **Step 1b (Exact Coordinate Factorization):**
For every `z ∈ ℂ`, every `h : Cube n → ℂ`, every `i : Fin n`, and every `x : Cube n`,
```
(T_z h)_i(x) = x_i · ((1 + L_{-i})^{-z} (∂_i h))(x).
``` -/
theorem T_z_coord_factorization {n : ℕ} (z : ℂ) (h : Cube n → ℂ) (i : Fin n) (x : Cube n) :
    opTzC z h i x = bitSignC (x i) * shiftedSubcubePowC i z (partialDerivC i h) x := by
  unfold opTzC shiftedSubcubePowC
  rw [fourier_inv_C (coordDerivC i (numberOpPowC (-z) h)) x, Finset.mul_sum]
  have hlhs :
      ∑ S : Finset (Fin n), fhatC (coordDerivC i (numberOpPowC (-z) h)) S * chiC S x =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => i ∈ S),
        ((S.card : ℝ) : ℂ) ^ (-z) * fhatC h S * chiC S x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [fhatC_coordDerivC, fhatC_numberOpPowC]
    split_ifs with hiS hS0
    · subst hS0; simp at hiS
    · rfl
    · ring
  have hrhs :
      ∑ T : Finset (Fin n),
        bitSignC (x i) * ((if i ∈ T then 0 else (((1 + (T.card : ℝ)) : ℝ) : ℂ) ^ (-z)) *
          fhatC (partialDerivC i h) T * chiC T x) =
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => i ∉ T),
        (((1 + (T.card : ℝ)) : ℝ) : ℂ) ^ (-z) * fhatC h (insert i T) * chiC (insert i T) x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [fhatC_partialDerivC]
    split_ifs with hiT
    · ring
    · unfold chiC; rw [Finset.prod_insert hiT]; ring
  rw [hlhs, hrhs]
  refine Finset.sum_nbij' (fun S => S.erase i) (fun T => insert i T) ?_ ?_ ?_ ?_ ?_
  · intro S _; simp
  · intro T _; simp
  · intro S hS; exact insert_erase (mem_filter.mp hS).2
  · intro T hT; exact erase_insert (mem_filter.mp hT).2
  · intro S hS
    have hiS : i ∈ S := (mem_filter.mp hS).2
    rw [insert_erase hiS]
    have hcard : (1 : ℝ) + ((S.erase i).card : ℝ) = (S.card : ℝ) := by
      have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hiS⟩
      rw [Finset.card_erase_of_mem hiS, Nat.cast_sub h1, Nat.cast_one]; ring
    rw [hcard]

/-- Real version of the exact coordinate factorization with constant-mode split:
`(T_q h)_i(x) = x_i · ĥ({i}) + (S_q h)_i(x)`. -/
theorem T_q_constant_mode_split {n : ℕ} (q : ℝ) (h : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    opTq q h i x = bitSign (x i) * fhat h {i} + opSq q h i x := by
  unfold opTq opSq shiftedSubcubePow
  rw [fourier_inv_R (coordDeriv i (numberOpPow (-(1 / q)) h)) x, Finset.mul_sum]
  have hfhat_mz : ∀ T : Finset (Fin n),
      fhat (partialDerivMeanZero i h) T =
        if T = ∅ then 0 else if i ∈ T then 0 else fhat h (insert i T) := by
    intro T
    have hsub : partialDerivMeanZero i h = fun y => partialDeriv i h y + (-fhat h {i}) * chi ∅ y := by
      funext y; unfold partialDerivMeanZero chi; simp; ring
    have hlin : fhat (partialDerivMeanZero i h) T =
        fhat (partialDeriv i h) T - fhat h {i} * expR (chi T) := by
      change expR (fun y => (partialDeriv i h y - fhat h {i}) * chi T y) =
        expR (fun y => partialDeriv i h y * chi T y) - fhat h {i} * expR (chi T)
      have : (fun y => (partialDeriv i h y - fhat h {i}) * chi T y) =
          fun y => partialDeriv i h y * chi T y + (-fhat h {i}) * chi T y := by
        funext y; ring
      rw [this]
      have hadd : expR (fun y => partialDeriv i h y * chi T y + (-fhat h {i}) * chi T y) =
          expR (fun y => partialDeriv i h y * chi T y) + expR (fun y => (-fhat h {i}) * chi T y) := by
        unfold expR; rw [Finset.sum_add_distrib, mul_add]
      rw [hadd, expR_smul]; ring
    rw [hlin, fhat_partialDeriv, expR_chi]
    by_cases hT0 : T = ∅
    · subst hT0; simp
    · by_cases hiT : i ∈ T <;> simp [hT0, hiT]
  have hlhs :
      ∑ S : Finset (Fin n), fhat (coordDeriv i (numberOpPow (-(1 / q)) h)) S * chi S x =
      bitSign (x i) * fhat h {i} +
      ∑ S ∈ ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => i ∈ S)).erase {i},
        (S.card : ℝ) ^ (-(1 / q)) * fhat h S * chi S x := by
    have hfilt :
        ∑ S : Finset (Fin n), fhat (coordDeriv i (numberOpPow (-(1 / q)) h)) S * chi S x =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => i ∈ S),
          (S.card : ℝ) ^ (-(1 / q)) * fhat h S * chi S x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [fhat_coordDeriv, fhat_numberOpPow]
      split_ifs with hiS hS0
      · subst hS0; simp at hiS
      · rfl
      · ring
    let s := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => i ∈ S)
    have hmem : ({i} : Finset (Fin n)) ∈ s := mem_filter.mpr ⟨mem_univ _, mem_singleton_self i⟩
    rw [hfilt]
    change ∑ S ∈ s, (S.card : ℝ) ^ (-(1 / q)) * fhat h S * chi S x =
      bitSign (x i) * fhat h {i} + ∑ S ∈ s.erase {i}, (S.card : ℝ) ^ (-(1 / q)) * fhat h S * chi S x
    rw [← Finset.add_sum_erase s _ hmem]
    congr 1
    simp [chi]; ring
  have hrhs :
      ∑ T : Finset (Fin n),
        bitSign (x i) * ((if i ∈ T then 0 else (1 + (T.card : ℝ)) ^ (-(1 / q))) *
          fhat (partialDerivMeanZero i h) T * chi T x) =
      ∑ T ∈ ((Finset.univ : Finset (Finset (Fin n))).filter (fun T => i ∉ T)).erase ∅,
        (1 + (T.card : ℝ)) ^ (-(1 / q)) * fhat h (insert i T) * chi (insert i T) x := by
    have hfilt :
        ∑ T : Finset (Fin n),
          bitSign (x i) * ((if i ∈ T then 0 else (1 + (T.card : ℝ)) ^ (-(1 / q))) *
            fhat (partialDerivMeanZero i h) T * chi T x) =
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => i ∉ T ∧ T ≠ ∅),
          (1 + (T.card : ℝ)) ^ (-(1 / q)) * fhat h (insert i T) * chi (insert i T) x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [hfhat_mz]
      by_cases hT0 : T = ∅
      · simp [hT0]
      · by_cases hiT : i ∈ T
        · simp [hT0, hiT]
        · simp only [hT0, hiT, ↓reduceIte, not_false_eq_true, ne_eq, true_and]
          unfold chi; rw [Finset.prod_insert hiT]; ring
    rw [hfilt]
    congr 1; ext T; simp [and_comm]
  rw [hlhs, hrhs]
  congr 1
  refine Finset.sum_nbij' (fun S => S.erase i) (fun T => insert i T) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [mem_erase, mem_filter] at hS
    rw [mem_erase, mem_filter]
    refine ⟨?_, mem_univ _, notMem_erase i S⟩
    intro hemp
    have : S = {i} := by
      rw [← insert_erase hS.2.2, hemp]; rfl
    exact hS.1 this
  · intro T hT
    rw [mem_erase, mem_filter] at hT
    rw [mem_erase, mem_filter]
    refine ⟨?_, mem_univ _, mem_insert_self i T⟩
    intro hsing
    have : T = ∅ := by
      have := congrArg (fun U => U.erase i) hsing
      simpa [erase_insert hT.2.2] using this
    exact hT.1 this
  · intro S hS; exact insert_erase (mem_filter.mp (mem_erase.mp hS).2).2
  · intro T hT; exact erase_insert (mem_filter.mp (mem_erase.mp hT).2).2
  · intro S hS
    have hiS : i ∈ S := (mem_filter.mp (mem_erase.mp hS).2).2
    rw [insert_erase hiS]
    have hcard : (1 : ℝ) + ((S.erase i).card : ℝ) = (S.card : ℝ) := by
      have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hiS⟩
      rw [Finset.card_erase_of_mem hiS, Nat.cast_sub h1, Nat.cast_one]; ring
    rw [hcard]

/-- **Step 2 (Exact `L^2 → ℓ^2(L^2)` Isometry at `Re(z) = 1/2`):**
For every mean-zero `h : Cube n → ℂ` (`fhatC h ∅ = 0`) and every `t : ℝ`,
with `z = 1/2 + i·t`:
```
∑_{i : Fin n} E_x[‖(T_z h)_i(x)‖^2] = E_x[‖h(x)‖^2].
``` -/
theorem T_z_isometry_half {n : ℕ} (t : ℝ) (h : Cube n → ℂ) (hmz : fhatC h ∅ = 0) :
    ∑ i : Fin n, expR (fun x => ‖opTzC ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) h i x‖ ^ 2) =
      expR (fun x => ‖h x‖ ^ 2) := by
  set z : ℂ := (1 / 2 : ℂ) + Complex.I * (t : ℂ)
  have hnorm_pow : ∀ m : ℕ, 1 ≤ m → ‖((m : ℝ) : ℂ) ^ (-z)‖ ^ 2 = ((m : ℝ))⁻¹ := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]
    have hre : (-z).re = -(1 / 2 : ℝ) := by dsimp only [z]; simp
    rw [hre, Real.rpow_neg hm_pos.le, ← Real.rpow_two, Real.inv_rpow (by positivity),
      ← Real.rpow_mul hm_pos.le]
    norm_num
  have hper_i : ∀ i : Fin n,
      expR (fun x => ‖opTzC z h i x‖ ^ 2) =
      ∑ S : Finset (Fin n), if i ∈ S then ((S.card : ℝ))⁻¹ * ‖fhatC h S‖ ^ 2 else 0 := by
    intro i
    rw [parseval_C]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold opTzC
    rw [fhatC_coordDerivC, fhatC_numberOpPowC]
    split_ifs with hiS hS0
    · subst hS0; simp at hiS
    · rw [norm_mul, mul_pow, hnorm_pow S.card (Finset.card_pos.mpr ⟨i, hiS⟩)]
    · simp
  simp_rw [hper_i]
  rw [Finset.sum_comm, parseval_C]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS0 : S = ∅
  · subst hS0; simp [hmz]
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
    field_simp [hcard_pos.ne']

/-- Step 2b: Mean-zero coordinate projection `S_{1/2 + it}` is a contraction `L^2 → ℓ^2(L^2)`. -/
theorem S_z_contraction_half {n : ℕ} (t : ℝ) (h : Cube n → ℂ) :
    ∑ i : Fin n, expR (fun x => ‖opSzC ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) h i x‖ ^ 2) ≤
      expR (fun x => ‖h x‖ ^ 2) := by
  set z : ℂ := (1 / 2 : ℂ) + Complex.I * (t : ℂ)
  -- For each i, ‖(S_z h)_i‖_2^2 = ∑_{S ∋ i, |S| ≥ 2} |S|^{-1} ‖ĥ(S)‖^2 ≤ ∑_{S ∋ i} |S|^{-1} ‖ĥ(S)‖^2
  have hnorm_pow : ∀ m : ℕ, 1 ≤ m → ‖((m : ℝ) : ℂ) ^ (-z)‖ ^ 2 = ((m : ℝ))⁻¹ := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]
    have hre : (-z).re = -(1 / 2 : ℝ) := by dsimp only [z]; simp
    rw [hre, Real.rpow_neg hm_pos.le, ← Real.rpow_two, Real.inv_rpow (by positivity),
      ← Real.rpow_mul hm_pos.le]
    norm_num
  have hper_i : ∀ i : Fin n,
      expR (fun x => ‖opSzC z h i x‖ ^ 2) ≤
      ∑ S : Finset (Fin n), if i ∈ S then ((S.card : ℝ))⁻¹ * ‖fhatC h S‖ ^ 2 else 0 := by
    intro i
    -- ‖x_i · g(x)‖ = ‖g(x)‖ since ‖bitSignC (x i)‖ = 1
    have hnorm_eq : (fun x => ‖opSzC z h i x‖ ^ 2) =
        fun x => ‖shiftedSubcubePowC i z (partialDerivMeanZeroC i h) x‖ ^ 2 := by
      funext x; unfold opSzC
      rw [norm_mul]
      have h1 : ‖bitSignC (x i)‖ = 1 := by cases x i <;> simp [bitSignC]
      rw [h1, one_mul]
    rw [hnorm_eq, parseval_C]
    have hfhat_sh : ∀ T : Finset (Fin n),
        fhatC (shiftedSubcubePowC i z (partialDerivMeanZeroC i h)) T =
        (if i ∈ T then 0 else (((1 + (T.card : ℝ)) : ℝ) : ℂ) ^ (-z)) *
          fhatC (partialDerivMeanZeroC i h) T := fun T => by
      unfold shiftedSubcubePowC; exact fhatC_linear_comb _ T
    have hfhat_mz : ∀ T : Finset (Fin n),
        fhatC (partialDerivMeanZeroC i h) T =
        if T = ∅ then 0 else if i ∈ T then 0 else fhatC h (insert i T) := by
      intro T
      have hlin : fhatC (partialDerivMeanZeroC i h) T =
          fhatC (partialDerivC i h) T - fhatC h {i} * expC (chiC T) := by
        change expC (fun y => (partialDerivC i h y - fhatC h {i}) * chiC T y) =
          expC (fun y => partialDerivC i h y * chiC T y) - fhatC h {i} * expC (chiC T)
        have : (fun y => (partialDerivC i h y - fhatC h {i}) * chiC T y) =
            fun y => partialDerivC i h y * chiC T y + (-fhatC h {i}) * chiC T y := by
          funext y; ring
        rw [this]
        have hadd : expC (fun y => partialDerivC i h y * chiC T y + (-fhatC h {i}) * chiC T y) =
            expC (fun y => partialDerivC i h y * chiC T y) + expC (fun y => (-fhatC h {i}) * chiC T y) := by
          unfold expC; rw [Finset.sum_add_distrib, mul_add]
        rw [hadd, expC_smul]; ring
      have hexp : expC (chiC T) = if T = ∅ then 1 else 0 := by
        have := chiC_orthog T ∅
        have h1 : (fun x => chiC T x * chiC ∅ x) = chiC T := by funext x; simp [chiC]
        rwa [h1] at this
      rw [hlin, fhatC_partialDerivC, hexp]
      by_cases hT0 : T = ∅
      · subst hT0; simp
      · by_cases hiT : i ∈ T <;> simp [hT0, hiT]
    have hlhs :
        ∑ T : Finset (Fin n), ‖fhatC (shiftedSubcubePowC i z (partialDerivMeanZeroC i h)) T‖ ^ 2 =
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => i ∉ T ∧ T ≠ ∅),
          ((1 + (T.card : ℝ)))⁻¹ * ‖fhatC h (insert i T)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [hfhat_sh, hfhat_mz]
      by_cases hT0 : T = ∅
      · simp [hT0]
      · by_cases hiT : i ∈ T
        · simp [hT0, hiT]
        · simp only [hT0, hiT, ↓reduceIte, not_false_eq_true, ne_eq, true_and]
          rw [norm_mul, mul_pow]
          have h1 : (((1 + (T.card : ℝ)) : ℝ) : ℂ) = (((1 + T.card : ℕ) : ℝ) : ℂ) := by push_cast; ring
          rw [h1, hnorm_pow (1 + T.card) (by omega)]
          push_cast; rfl
    rw [hlhs, ← Finset.sum_filter]
    have hbij :
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => i ∉ T ∧ T ≠ ∅),
          ((1 + (T.card : ℝ)))⁻¹ * ‖fhatC h (insert i T)‖ ^ 2 =
        ∑ S ∈ ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => i ∈ S)).erase {i},
          ((S.card : ℝ))⁻¹ * ‖fhatC h S‖ ^ 2 := by
      refine Finset.sum_nbij' (fun T => insert i T) (fun S => S.erase i) ?_ ?_ ?_ ?_ ?_
      · intro T hT
        rw [mem_filter] at hT; rw [mem_erase, mem_filter]
        refine ⟨?_, mem_univ _, mem_insert_self i T⟩
        intro hsing
        have : T = ∅ := by have := congrArg (fun U => U.erase i) hsing; simpa [erase_insert hT.2.1] using this
        exact hT.2.2 this
      · intro S hS
        rw [mem_erase, mem_filter] at hS; rw [mem_filter]
        refine ⟨mem_univ _, notMem_erase i S, ?_⟩
        intro hemp; exact hS.1 (by rw [← insert_erase hS.2.2, hemp]; rfl)
      · intro T hT; exact erase_insert (mem_filter.mp hT).2.1
      · intro S hS; exact insert_erase (mem_filter.mp (mem_erase.mp hS).2).2
      · intro T hT
        rw [Finset.card_insert_of_notMem (mem_filter.mp hT).2.1]
        push_cast; ring_nf
    rw [hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
  calc ∑ i : Fin n, expR (fun x => ‖opSzC z h i x‖ ^ 2)
      ≤ ∑ i : Fin n, ∑ S : Finset (Fin n), if i ∈ S then ((S.card : ℝ))⁻¹ * ‖fhatC h S‖ ^ 2 else 0 :=
        Finset.sum_le_sum fun i _ => hper_i i
    _ = ∑ S : Finset (Fin n), ∑ i : Fin n, if i ∈ S then ((S.card : ℝ))⁻¹ * ‖fhatC h S‖ ^ 2 else 0 :=
        Finset.sum_comm
    _ ≤ ∑ S : Finset (Fin n), ‖fhatC h S‖ ^ 2 := by
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases hS0 : S = ∅
        · subst hS0; simp
        · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
          field_simp [hcard_pos.ne']; rfl
    _ = expR (fun x => ‖h x‖ ^ 2) := (parseval_C h).symm

/-! ### Section 4: Step 3 (Constant-Mode Split) & External Hypothesis Record (0 `axiom`s) -/

/-- Weighted 2-way Hölder on a finite set (self-contained helper). -/
private lemma holder2_finset {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = 1) :
    ∑ i ∈ s, a i ^ α * b i ^ β ≤ (∑ i ∈ s, a i) ^ α * (∑ i ∈ s, b i) ^ β := by
  set A := ∑ i ∈ s, a i
  set B := ∑ i ∈ s, b i
  have hA : 0 ≤ A := Finset.sum_nonneg ha
  have hB : 0 ≤ B := Finset.sum_nonneg hb
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have ha0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hA0.symm
    rw [Finset.sum_eq_zero fun i hi => by rw [ha0 i hi, Real.zero_rpow hα.ne', zero_mul],
      ← hA0, Real.zero_rpow hα.ne', zero_mul]
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · have hb0 := (Finset.sum_eq_zero_iff_of_nonneg hb).mp hB0.symm
    rw [Finset.sum_eq_zero fun i hi => by rw [hb0 i hi, Real.zero_rpow hβ.ne', mul_zero],
      ← hB0, Real.zero_rpow hβ.ne', mul_zero]
  have hstep : ∑ i ∈ s, (a i / A) ^ α * (b i / B) ^ β ≤ 1 := by
    calc ∑ i ∈ s, (a i / A) ^ α * (b i / B) ^ β
        ≤ ∑ i ∈ s, (α * (a i / A) + β * (b i / B)) :=
          Finset.sum_le_sum fun i hi => Real.geom_mean_le_arith_mean2_weighted hα.le hβ.le
            (div_nonneg (ha i hi) hApos.le) (div_nonneg (hb i hi) hBpos.le) hsum
      _ = α * (A / A) + β * (B / B) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div]
      _ = 1 := by rw [div_self hApos.ne', div_self hBpos.ne']; linarith
  have hfactor :
      ∑ i ∈ s, a i ^ α * b i ^ β = (A ^ α * B ^ β) * ∑ i ∈ s, (a i / A) ^ α * (b i / B) ^ β := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
    rw [Real.div_rpow (ha i hi) hApos.le, Real.div_rpow (hb i hi) hBpos.le]
    have hAα : A ^ α ≠ 0 := (Real.rpow_pos_of_pos hApos α).ne'
    have hBβ : B ^ β ≠ 0 := (Real.rpow_pos_of_pos hBpos β).ne'
    field_simp [hAα, hBβ]
  rw [hfactor]
  calc _ ≤ (A ^ α * B ^ β) * 1 :=
        mul_le_mul_of_nonneg_left hstep (mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _))
    _ = A ^ α * B ^ β := mul_one _

/-- Monotonicity of `L^r` norms on the probability space `Cube n`: `‖h‖_2 ≤ ‖h‖_q` for `q ≥ 2`. -/
lemma l2Norm_le_lpNorm {n : ℕ} {q : ℝ} (hq : 2 ≤ q) (h : Cube n → ℝ) :
    l2Norm h ≤ lpNorm q h := by
  by_cases hq2 : q = 2
  · subst hq2
    have hsum : (∑ x : Cube n, (h x) ^ 2) = ∑ x : Cube n, |h x| ^ (2 : ℝ) :=
      Finset.sum_congr rfl fun x _ => by rw [Real.rpow_two, sq_abs]
    unfold l2Norm lpNorm expR
    rw [Real.sqrt_eq_rpow, hsum]
  have hq_gt2 : 2 < q := lt_of_le_of_ne hq (Ne.symm hq2)
  have hq_pos : 0 < q := by linarith
  have hrew : expR (fun x => (h x) ^ 2) =
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, (|h x| ^ q) ^ (2 / q) * (1 : ℝ) ^ (1 - 2 / q) := by
    unfold expR; congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.one_rpow, mul_one, ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq_pos.ne',
      Real.rpow_two, sq_abs]
  have hhold := holder2_finset (Finset.univ : Finset (Cube n))
    (fun x => |h x| ^ q) (fun _ => (1 : ℝ))
    (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (fun _ _ => zero_le_one)
    (div_pos two_pos hq_pos) (by rw [sub_pos, div_lt_one hq_pos]; exact hq_gt2) (by ring)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h1sum : ∑ _x : Cube n, (1 : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [h1sum] at hhold
  have hle : expR (fun x => (h x) ^ 2) ≤ (expR (fun x => |h x| ^ q)) ^ (2 / q) := by
    rw [hrew]
    unfold expR
    rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
    have hpow2n : (((2 : ℝ) ^ n)⁻¹) * ((2 : ℝ) ^ n) ^ (1 - 2 / q) = (((2 : ℝ) ^ n)⁻¹) ^ (2 / q) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add h2n_pos, ← Real.rpow_mul h2n_pos.le]
      congr 1; ring
    calc ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, (|h x| ^ q) ^ (2 / q) * (1 : ℝ) ^ (1 - 2 / q)
        ≤ ((2 : ℝ) ^ n)⁻¹ * ((∑ x : Cube n, |h x| ^ q) ^ (2 / q) * ((2 : ℝ) ^ n) ^ (1 - 2 / q)) :=
          mul_le_mul_of_nonneg_left hhold (by positivity)
      _ = (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n) ^ (1 - 2 / q)) * (∑ x : Cube n, |h x| ^ q) ^ (2 / q) := by ring
      _ = (((2 : ℝ) ^ n)⁻¹) ^ (2 / q) * (∑ x : Cube n, |h x| ^ q) ^ (2 / q) := by rw [hpow2n]
  unfold l2Norm lpNorm
  rw [Real.sqrt_eq_rpow]
  have hpow := Real.rpow_le_rpow
    (by unfold expR; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_mul (expR_abs_rpow_nonneg q h)] at hpow
  simpa only [show 2 / q * (1 / 2) = 1 / q by field_simp [hq_pos.ne']] using hpow

/-- **Step 3 (Constant-Mode Split Bound):**
For every `q ≥ 2` and every `h : Cube n → ℝ`, the degree-1 constant-mode vector
`c_i(x) = x_i · ĥ({i})` satisfies `‖c‖_{ℓ^q(L^q)} ≤ ‖h‖_2 ≤ ‖h‖_q`. -/
theorem constant_mode_lq_bound {n : ℕ} {q : ℝ} (hq : 2 ≤ q) (h : Cube n → ℝ) :
    vecLpNorm q (fun i x => bitSign (x i) * fhat h {i}) ≤ lpNorm q h := by
  have hq_pos : 0 < q := by linarith
  -- First simplify ‖c‖_{ℓ^q(L^q)} = (∑ i, |ĥ({i})|^q)^{1/q}
  have hvec_eq :
      vecLpNorm q (fun i x => bitSign (x i) * fhat h {i}) =
      (∑ i : Fin n, |fhat h {i}| ^ q) ^ (1 / q) := by
    unfold vecLpNorm
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have hconst : (fun x : Cube n => |bitSign (x i) * fhat h {i}| ^ q) = fun _ => |fhat h {i}| ^ q := by
      funext x; rw [abs_mul]
      have : |bitSign (x i)| = 1 := by cases x i <;> simp [bitSign]
      rw [this, one_mul]
    rw [hconst, expR_const]
  rw [hvec_eq]
  -- ℓ^2 ↪ ℓ^q for q ≥ 2: (∑_i |a_i|^q)^{1/q} ≤ (∑_i a_i^2)^{1/2}
  have hell2_le : (∑ i : Fin n, |fhat h {i}| ^ q) ^ (1 / q) ≤ (∑ i : Fin n, (fhat h {i}) ^ 2) ^ (1 / 2 : ℝ) := by
    set S2 := ∑ i : Fin n, (fhat h {i}) ^ 2
    have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases eq_or_lt_of_le hS2_nn with h0 | hpos
    · have ha0 : ∀ i : Fin n, (fhat h {i}) ^ 2 = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0.symm i (mem_univ i)
      have hlhs0 : ∑ i : Fin n, |fhat h {i}| ^ q = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [sq_eq_zero_iff.mp (ha0 i), abs_zero, Real.zero_rpow hq_pos.ne']
      rw [hlhs0, ← h0, Real.zero_rpow (one_div_pos.mpr hq_pos).ne', Real.zero_rpow (by norm_num)]
    · have hterm : ∀ i : Fin n, (|fhat h {i}| / Real.sqrt S2) ^ q ≤ (|fhat h {i}| / Real.sqrt S2) ^ (2 : ℝ) := by
        intro i
        have hle1 : |fhat h {i}| / Real.sqrt S2 ≤ 1 := by
          rw [div_le_one (Real.sqrt_pos.mpr hpos)]
          have hsq : |fhat h {i}| ^ 2 ≤ S2 := by
            rw [sq_abs]
            exact Finset.single_le_sum (f := fun j => (fhat h {j}) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
          calc |fhat h {i}| = Real.sqrt (|fhat h {i}| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
            _ ≤ Real.sqrt S2 := Real.sqrt_le_sqrt hsq
        exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hle1 (by norm_num) hq
      have hsum_le1 : ∑ i : Fin n, (|fhat h {i}| / Real.sqrt S2) ^ q ≤ 1 := by
        calc ∑ i : Fin n, (|fhat h {i}| / Real.sqrt S2) ^ q
            ≤ ∑ i : Fin n, (|fhat h {i}| / Real.sqrt S2) ^ (2 : ℝ) := Finset.sum_le_sum fun i _ => hterm i
          _ = (∑ i : Fin n, (fhat h {i}) ^ 2) / S2 := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Real.rpow_two, div_pow, sq_abs, Real.sq_sqrt hpos.le]
          _ = 1 := div_self hpos.ne'
      have hfactor : ∑ i : Fin n, |fhat h {i}| ^ q = (Real.sqrt S2) ^ q * ∑ i : Fin n, (|fhat h {i}| / Real.sqrt S2) ^ q := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.div_rpow (abs_nonneg _) (Real.sqrt_nonneg _)]
        have hne : (Real.sqrt S2) ^ q ≠ 0 := (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hpos) q).ne'
        field_simp [hne]
      have hle_q : ∑ i : Fin n, |fhat h {i}| ^ q ≤ (Real.sqrt S2) ^ q := by
        rw [hfactor]; nlinarith [hsum_le1, Real.rpow_nonneg (Real.sqrt_nonneg S2) q]
      have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
        hle_q (one_div_pos.mpr hq_pos).le
      rw [← Real.rpow_mul (Real.sqrt_nonneg S2), mul_one_div_cancel hq_pos.ne', Real.rpow_one,
        Real.sqrt_eq_rpow] at hpow
      exact hpow
  -- Degree-1 energy ≤ total L^2 energy (Parseval)
  have hdeg1_le_l2 : (∑ i : Fin n, (fhat h {i}) ^ 2) ^ (1 / 2 : ℝ) ≤ l2Norm h := by
    unfold l2Norm
    rw [parseval_R, Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) _ (by norm_num)
    have himg : ∑ i : Fin n, (fhat h {i}) ^ 2 =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).image (fun i => ({i} : Finset (Fin n))), (fhat h S) ^ 2 := by
      rw [Finset.sum_image]; intro i _ j _ heq; exact Finset.singleton_injective heq
    rw [himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  exact hell2_le.trans (hdeg1_le_l2.trans (l2Norm_le_lpNorm hq h))

/-- **External Published Theorem Parameter (0 `axiom`s):**
Dimension-free upper-scale complex interpolation `[ℓ^∞(BMO_0(√L_{-i})), ℓ^2(L_0^2)]_{2/q} = ℓ^q(L_0^q)`
for the direct-sum hypercube heat semigroup `⊕_{i=1}^n e^{-t L_{-i}}`, combining:
1. **Ferguson–Mei–Simanek (2019)**, *Adv. Math.* **347**, 408–441 (`arXiv:1701.06623`),
   **Theorem 3** (bounded `H^∞(S_η)`-calculus on `BMO(√L)` for Bakry–Émery `Γ_2 ≥ 0`
   symmetric Markov semigroups, applied to `(1 + L_{-i})^{-it}` with `η = 3π/4`), and
2. **Junge–Mei (2012)**, *Math. Ann.* **352**, no. 3, 691–743 (`arXiv:1111.6194`),
   **Theorem 5.2(i)** (and Rota's dilation theorem, FMS 2019 Remark & Lemma 11, interpolating
   directly on `[BMO(√L), L_0^2]_θ = L_0^{2/(1-θ)}` without appealing to `H^1–BMO` duality).

Together with our internally proved `S_z_contraction_half` (`Re(z) = 1/2`), this yields a
dimension-free constant `M_q ≥ 0` bounding `S_q : L^q(Cube n) → ℓ^q([n]; L^q(Cube n))`. -/
structure DirectSumBMOInterpolationHyp (q M_q : ℝ) : Prop where
  nonneg : 0 ≤ M_q
  meanZero_bound :
    ∀ {n : ℕ} (h : Cube n → ℝ), vecLpNorm q (opSq q h) ≤ M_q * lpNorm q h

/-- Minkowski triangle inequality in `ℓ^q([n]; L^q(Cube n))` for `q ≥ 1`. -/
lemma vecLpNorm_add_le {n : ℕ} {q : ℝ} (hq : 1 ≤ q) (u v : Fin n → Cube n → ℝ) :
    vecLpNorm q (fun i x => u i x + v i x) ≤ vecLpNorm q u + vecLpNorm q v := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  unfold vecLpNorm expR
  have h2n_pos : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
  have hrew : ∀ w : Fin n → Cube n → ℝ,
      (∑ i : Fin n, ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, |w i x| ^ q) ^ (1 / q) =
      (((2 : ℝ) ^ n)⁻¹) ^ (1 / q) * (∑ p : Fin n × Cube n, |w p.1 p.2| ^ q) ^ (1 / q) := by
    intro w
    rw [← Finset.mul_sum, ← Fintype.sum_prod_type',
      Real.mul_rpow h2n_pos.le (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
  rw [hrew (fun i x => u i x + v i x), hrew u, hrew v, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg h2n_pos.le _)
  exact Real.Lp_add_le Finset.univ (fun p : Fin n × Cube n => u p.1 p.2)
    (fun p : Fin n × Cube n => v p.1 p.2) hq

/-- **Theorem 41 (Primal Strong-Type `(q, q)` Bound for `T_q`):**
Under `DirectSumBMOInterpolationHyp q M_q`, for every `q ≥ 2`, every `n`, and every
`h : Cube n → ℝ`:
```
‖T_q h‖_{ℓ^q(L^q)} ≤ (1 + M_q) · ‖h‖_q.
``` -/
theorem T_q_strong_type {q M_q : ℝ} (hq : 2 ≤ q) (hint : DirectSumBMOInterpolationHyp q M_q)
    {n : ℕ} (h : Cube n → ℝ) :
    vecLpNorm q (opTq q h) ≤ (1 + M_q) * lpNorm q h := by
  have hsplit : opTq q h = fun i x => (bitSign (x i) * fhat h {i}) + opSq q h i x := by
    funext i x; exact T_q_constant_mode_split q h i x
  rw [hsplit]
  calc vecLpNorm q (fun i x => bitSign (x i) * fhat h {i} + opSq q h i x)
      ≤ vecLpNorm q (fun i x => bitSign (x i) * fhat h {i}) + vecLpNorm q (opSq q h) :=
        vecLpNorm_add_le (by linarith) _ _
    _ ≤ lpNorm q h + M_q * lpNorm q h :=
        add_le_add (constant_mode_lq_bound hq h) (hint.meanZero_bound h)
    _ = (1 + M_q) * lpNorm q h := by ring

/-! ### Section 5: Exact Banach Duality (`T_q ↔ T_q^*`) & Critical Fractional Sobolev Inequality -/

/-- Exact pairing identity `⟨T_q^* u, h⟩ = ∑_i ⟨u_i, (T_q h)_i⟩`. -/
lemma pairing_TqAdj_eq_Tq {n : ℕ} (q : ℝ) (u : Fin n → Cube n → ℝ) (h : Cube n → ℝ) :
    expR (fun x => opTqAdj q u x * h x) =
      ∑ i : Fin n, expR (fun x => u i x * opTq q h i x) := by
  have hlhs : (fun x => opTqAdj q u x * h x) =
      fun x => ∑ i : Fin n, numberOpPow (-(1 / q)) (coordDeriv i (u i)) x * h x := by
    funext x; unfold opTqAdj; rw [Finset.sum_mul]
  rw [hlhs, expR_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [plancherel_R, plancherel_R]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold opTq
  rw [fhat_numberOpPow, fhat_coordDeriv, fhat_coordDeriv, fhat_numberOpPow]
  split_ifs <;> ring

/-- Evaluating `T_q^*` on a gradient `u_i = D_i f` recovers `L^{1/p} f` when `1/p + 1/q = 1`. -/
lemma opTqAdj_grad_eq_numberOpPow {n : ℕ} {p q : ℝ} (hpq : 1 / p + 1 / q = 1)
    (f : Cube n → ℝ) (x : Cube n) :
    opTqAdj q (fun i => coordDeriv i f) x = numberOpPow (1 / p) f x := by
  -- Show both sides have identical Walsh–Fourier coefficients
  have hfhat_eq : ∀ S : Finset (Fin n),
      fhat (opTqAdj q (fun i => coordDeriv i f)) S = fhat (numberOpPow (1 / p) f) S := by
    intro S
    change expR (fun y => (∑ i : Fin n, numberOpPow (-(1 / q)) (coordDeriv i (coordDeriv i f)) y) * chi S y) =
      fhat (numberOpPow (1 / p) f) S
    have hrew : (fun y => (∑ i : Fin n, numberOpPow (-(1 / q)) (coordDeriv i (coordDeriv i f)) y) * chi S y) =
        fun y => ∑ i : Fin n, numberOpPow (-(1 / q)) (coordDeriv i (coordDeriv i f)) y * chi S y := by
      funext y; rw [Finset.sum_mul]
    rw [hrew, expR_sum]
    have hterm : ∀ i : Fin n,
        expR (fun y => numberOpPow (-(1 / q)) (coordDeriv i (coordDeriv i f)) y * chi S y) =
        if i ∈ S then (if S = ∅ then 0 else (S.card : ℝ) ^ (-(1 / q))) * fhat f S else 0 := by
      intro i
      change fhat (numberOpPow (-(1 / q)) (coordDeriv i (coordDeriv i f))) S = _
      rw [fhat_numberOpPow, fhat_coordDeriv, fhat_coordDeriv]
      split_ifs <;> ring
    simp_rw [hterm]
    rw [fhat_numberOpPow]
    by_cases hS0 : S = ∅
    · subst hS0; simp
    · simp only [hS0, ↓reduceIte]
      have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      congr 1
      conv_lhs => arg 1; rw [← Real.rpow_one (S.card : ℝ)]
      rw [← Real.rpow_add hcard_pos]
      congr 1; linarith
  rw [fourier_inv_R (opTqAdj q (fun i => coordDeriv i f)) x,
    fourier_inv_R (numberOpPow (1 / p) f) x]
  exact Finset.sum_congr rfl fun S _ => by rw [hfhat_eq S]

/-- Vector Hölder inequality: `∑_i E[u_i v_i] ≤ ‖u‖_{ℓ^p(L^p)} · ‖v‖_{ℓ^q(L^q)}`. -/
lemma vec_holder_pairing {n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : 1 / p + 1 / q = 1)
    (u v : Fin n → Cube n → ℝ) :
    ∑ i : Fin n, expR (fun x => u i x * v i x) ≤ vecLpNorm p u * vecLpNorm q v := by
  have h1 : ∑ i : Fin n, expR (fun x => u i x * v i x) ≤
      ∑ i : Fin n, expR (fun x => |u i x| * |v i x|) :=
    Finset.sum_le_sum fun i _ => by
      unfold expR
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => by
        calc u i x * v i x ≤ |u i x * v i x| := le_abs_self _
          _ = |u i x| * |v i x| := abs_mul _ _) (by positivity)
  have h2 : ∑ i : Fin n, expR (fun x => |u i x| * |v i x|) ≤ vecLpNorm p u * vecLpNorm q v := by
    unfold vecLpNorm expR
    rw [← Finset.mul_sum, ← Fintype.sum_prod_type']
    have hsplit : ∀ w : Fin n × Cube n,
        |u w.1 w.2| * |v w.1 w.2| = (|u w.1 w.2| ^ p) ^ (1 / p) * (|v w.1 w.2| ^ q) ^ (1 / q) := fun w => by
      rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
        mul_one_div_cancel hp.ne', mul_one_div_cancel hq.ne', Real.rpow_one, Real.rpow_one]
    simp_rw [hsplit]
    have hh := holder2_finset (Finset.univ : Finset (Fin n × Cube n))
      (fun w => |u w.1 w.2| ^ p) (fun w => |v w.1 w.2| ^ q)
      (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      (one_div_pos.mpr hp) (one_div_pos.mpr hq) hpq
    have h2n_pos : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
    have hr1 : (∑ i : Fin n, ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, |u i x| ^ p) ^ (1 / p) =
        (((2 : ℝ) ^ n)⁻¹) ^ (1 / p) * (∑ w : Fin n × Cube n, |u w.1 w.2| ^ p) ^ (1 / p) := by
      rw [← Finset.mul_sum, ← Fintype.sum_prod_type',
        Real.mul_rpow h2n_pos.le (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
    have hr2 : (∑ i : Fin n, ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, |v i x| ^ q) ^ (1 / q) =
        (((2 : ℝ) ^ n)⁻¹) ^ (1 / q) * (∑ w : Fin n × Cube n, |v w.1 w.2| ^ q) ^ (1 / q) := by
      rw [← Finset.mul_sum, ← Fintype.sum_prod_type',
        Real.mul_rpow h2n_pos.le (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
    rw [hr1, hr2]
    have h2pow : (((2 : ℝ) ^ n)⁻¹) ^ (1 / p) * (((2 : ℝ) ^ n)⁻¹) ^ (1 / q) = ((2 : ℝ) ^ n)⁻¹ := by
      rw [← Real.rpow_add h2n_pos, hpq, Real.rpow_one]
    calc ((2 : ℝ) ^ n)⁻¹ * ∑ w : Fin n × Cube n, (|u w.1 w.2| ^ p) ^ (1 / p) * (|v w.1 w.2| ^ q) ^ (1 / q)
        ≤ ((2 : ℝ) ^ n)⁻¹ * ((∑ w : Fin n × Cube n, |u w.1 w.2| ^ p) ^ (1 / p) *
            (∑ w : Fin n × Cube n, |v w.1 w.2| ^ q) ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left hh h2n_pos.le
      _ = (((2 : ℝ) ^ n)⁻¹ ^ (1 / p) * ((2 : ℝ) ^ n)⁻¹ ^ (1 / q)) *
            ((∑ w : Fin n × Cube n, |u w.1 w.2| ^ p) ^ (1 / p) *
            (∑ w : Fin n × Cube n, |v w.1 w.2| ^ q) ^ (1 / q)) := by rw [h2pow]
      _ = _ := by ring
  exact h1.trans h2

/-- Scalar Hölder pairing `E[g h] ≤ ‖g‖_p · ‖h‖_q`. -/
lemma scalar_holder_pairing {n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : 1 / p + 1 / q = 1)
    (g h : Cube n → ℝ) :
    expR (fun x => g x * h x) ≤ lpNorm p g * lpNorm q h := by
  have h1 : expR (fun x => g x * h x) ≤ expR (fun x => |g x| * |h x|) := by
    unfold expR; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => by
      calc g x * h x ≤ |g x * h x| := le_abs_self _
        _ = |g x| * |h x| := abs_mul _ _) (by positivity)
  have h2 : expR (fun x => |g x| * |h x|) ≤ lpNorm p g * lpNorm q h := by
    unfold lpNorm expR
    have hsplit : ∀ x : Cube n, |g x| * |h x| = (|g x| ^ p) ^ (1 / p) * (|h x| ^ q) ^ (1 / q) := fun x => by
      rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
        mul_one_div_cancel hp.ne', mul_one_div_cancel hq.ne', Real.rpow_one, Real.rpow_one]
    simp_rw [hsplit]
    have hh := holder2_finset (Finset.univ : Finset (Cube n))
      (fun x => |g x| ^ p) (fun x => |h x| ^ q)
      (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      (one_div_pos.mpr hp) (one_div_pos.mpr hq) hpq
    have h2n_pos : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
    rw [Real.mul_rpow h2n_pos.le (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
      Real.mul_rpow h2n_pos.le (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
    have h2pow : (((2 : ℝ) ^ n)⁻¹) ^ (1 / p) * (((2 : ℝ) ^ n)⁻¹) ^ (1 / q) = ((2 : ℝ) ^ n)⁻¹ := by
      rw [← Real.rpow_add h2n_pos, hpq, Real.rpow_one]
    calc ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, (|g x| ^ p) ^ (1 / p) * (|h x| ^ q) ^ (1 / q)
        ≤ ((2 : ℝ) ^ n)⁻¹ * ((∑ x : Cube n, |g x| ^ p) ^ (1 / p) * (∑ x : Cube n, |h x| ^ q) ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left hh h2n_pos.le
      _ = (((2 : ℝ) ^ n)⁻¹ ^ (1 / p) * ((2 : ℝ) ^ n)⁻¹ ^ (1 / q)) *
            ((∑ x : Cube n, |g x| ^ p) ^ (1 / p) * (∑ x : Cube n, |h x| ^ q) ^ (1 / q)) := by rw [h2pow]
      _ = _ := by ring
  exact h1.trans h2

/-- **Exact Banach Duality (`T_q : L^q → ℓ^q(L^q)` ↔ `T_q^* : ℓ^p(L^p) → L^p`):**
For every `p, q > 1` with `1/p + 1/q = 1` and every `C ≥ 0`:
```
(∀ h, ‖T_q h‖_{ℓ^q(L^q)} ≤ C · ‖h‖_q) ↔ (∀ u, ‖T_q^* u‖_p^p ≤ C^p · ∑_i ‖u_i‖_p^p).
``` -/
theorem banach_duality_Tq_iff_adjoint {n : ℕ} {p q C : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) (hC : 0 ≤ C) :
    (∀ h : Cube n → ℝ, vecLpNorm q (opTq q h) ≤ C * lpNorm q h) ↔
    (∀ u : Fin n → Cube n → ℝ, (lpNorm p (opTqAdj q u)) ^ p ≤ C ^ p * ∑ i : Fin n, (lpNorm p (u i)) ^ p) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hpm1 : p - 1 = p / q := by
    have : 1 - 1 / p = 1 / q := by linarith
    have hmul := congrArg (p * ·) this
    rw [mul_sub, mul_one, mul_one_div_cancel hp_pos.ne'] at hmul
    linarith [show p * (1 / q) = p / q by ring]
  have hqm1 : q - 1 = q / p := by
    have : 1 - 1 / q = 1 / p := by linarith
    have hmul := congrArg (q * ·) this
    rw [mul_sub, mul_one, mul_one_div_cancel hq_pos.ne'] at hmul
    linarith [show q * (1 / p) = q / p by ring]
  have hvec_pow : ∀ u : Fin n → Cube n → ℝ,
      (vecLpNorm p u) ^ p = ∑ i : Fin n, (lpNorm p (u i)) ^ p := by
    intro u
    unfold vecLpNorm lpNorm
    rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => expR_abs_rpow_nonneg p (u i)),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.rpow_mul (expR_abs_rpow_nonneg p (u i)), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hlp_nn : ∀ {r : ℝ} (f : Cube n → ℝ), 0 ≤ lpNorm r f := fun f =>
    Real.rpow_nonneg (expR_abs_rpow_nonneg _ f) _
  have hvec_nn : ∀ {r : ℝ} (w : Fin n → Cube n → ℝ), 0 ≤ vecLpNorm r w := fun w =>
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ => expR_abs_rpow_nonneg _ (w i)) _
  constructor
  · -- Forward: ‖T_q h‖_{ℓ^q(L^q)} ≤ C ‖h‖_q ⟹ ‖T_q^* u‖_p^p ≤ C^p ∑_i ‖u_i‖_p^p
    intro hTq u
    set g := opTqAdj q u
    have hg_nn : 0 ≤ lpNorm p g := hlp_nn g
    rcases eq_or_lt_of_le hg_nn with hg0 | hg_pos
    · rw [← hg0, Real.zero_rpow hp_pos.ne']
      exact mul_nonneg (Real.rpow_nonneg hC p) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hlp_nn (u i)) _)
    · -- Dual extremal test function h(x) = sgn(g(x)) |g(x)|^{p - 1}
      let h : Cube n → ℝ := fun x => (if 0 ≤ g x then (1 : ℝ) else -1) * |g x| ^ (p - 1)
      have hpair : expR (fun x => g x * h x) = (lpNorm p g) ^ p := by
        unfold lpNorm
        rw [← Real.rpow_mul (expR_abs_rpow_nonneg p g), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        congr 1; funext x; dsimp only [h]
        have habs_mul : g x * (if 0 ≤ g x then (1 : ℝ) else -1) = |g x| := by
          split_ifs with hgx
          · rw [mul_one, abs_of_nonneg hgx]
          · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hgx)]
        calc g x * ((if 0 ≤ g x then (1 : ℝ) else -1) * |g x| ^ (p - 1))
            = (g x * (if 0 ≤ g x then (1 : ℝ) else -1)) * |g x| ^ (p - 1) := by ring
          _ = |g x| * |g x| ^ (p - 1) := by rw [habs_mul]
          _ = |g x| ^ (1 : ℝ) * |g x| ^ (p - 1) := by rw [Real.rpow_one]
          _ = |g x| ^ p := by
              rw [← Real.rpow_add' (abs_nonneg _) (by linarith)]
              congr 1; ring
      have hnorm_h : lpNorm q h = (lpNorm p g) ^ (p - 1) := by
        unfold lpNorm
        have hrew : (fun x => |h x| ^ q) = fun x => |g x| ^ p := by
          funext x; dsimp only [h]
          rw [abs_mul]
          have h1 : |(if 0 ≤ g x then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
          rw [h1, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (abs_nonneg _), hpm1, div_mul_cancel₀ _ hq_pos.ne']
        rw [hrew, ← Real.rpow_mul (expR_abs_rpow_nonneg p g), hpm1]
        congr 1; field_simp [hp_pos.ne', hq_pos.ne']
      have hbound : (lpNorm p g) ^ p ≤ C * vecLpNorm p u * (lpNorm p g) ^ (p - 1) := by
        calc (lpNorm p g) ^ p
            = expR (fun x => g x * h x) := hpair.symm
          _ = ∑ i : Fin n, expR (fun x => u i x * opTq q h i x) := pairing_TqAdj_eq_Tq q u h
          _ ≤ vecLpNorm p u * vecLpNorm q (opTq q h) := vec_holder_pairing hp_pos hq_pos hpq u (opTq q h)
          _ ≤ vecLpNorm p u * (C * lpNorm q h) := mul_le_mul_of_nonneg_left (hTq h) (hvec_nn u)
          _ = C * vecLpNorm p u * (lpNorm p g) ^ (p - 1) := by rw [hnorm_h]; ring
      have hdiv : lpNorm p g ≤ C * vecLpNorm p u := by
        have hpm1_pos : 0 < (lpNorm p g) ^ (p - 1) := Real.rpow_pos_of_pos hg_pos _
        have hpow_split : (lpNorm p g) ^ p = lpNorm p g * (lpNorm p g) ^ (p - 1) := by
          conv_lhs => arg 2; rw [show p = 1 + (p - 1) by ring]
          rw [Real.rpow_add hg_pos, Real.rpow_one]
        rw [hpow_split] at hbound
        nlinarith [hpm1_pos, hbound]
      have hpow_p := Real.rpow_le_rpow hg_nn hdiv hp_pos.le
      rw [Real.mul_rpow hC (hvec_nn u), hvec_pow] at hpow_p
      exact hpow_p
  · -- Backward: ‖T_q^* u‖_p^p ≤ C^p ∑_i ‖u_i‖_p^p ⟹ ‖T_q h‖_{ℓ^q(L^q)} ≤ C ‖h‖_q
    intro hAdj h
    set v := opTq q h
    have hv_nn : 0 ≤ vecLpNorm q v := hvec_nn v
    rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
    · rw [← hv0]; exact mul_nonneg hC (hlp_nn h)
    · -- Dual extremal test vector u_i(x) = sgn(v_i(x)) |v_i(x)|^{q - 1}
      let u : Fin n → Cube n → ℝ := fun i x => (if 0 ≤ v i x then (1 : ℝ) else -1) * |v i x| ^ (q - 1)
      have hpair : ∑ i : Fin n, expR (fun x => u i x * v i x) = (vecLpNorm q v) ^ q := by
        unfold vecLpNorm
        rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => expR_abs_rpow_nonneg q (v i)),
          one_div_mul_cancel hq_pos.ne', Real.rpow_one]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; funext x; dsimp only [u]
        have habs_mul : (if 0 ≤ v i x then (1 : ℝ) else -1) * v i x = |v i x| := by
          split_ifs with hvx
          · rw [one_mul, abs_of_nonneg hvx]
          · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hvx)]
        calc ((if 0 ≤ v i x then (1 : ℝ) else -1) * |v i x| ^ (q - 1)) * v i x
            = ((if 0 ≤ v i x then (1 : ℝ) else -1) * v i x) * |v i x| ^ (q - 1) := by ring
          _ = |v i x| ^ (1 : ℝ) * |v i x| ^ (q - 1) := by rw [habs_mul, Real.rpow_one]
          _ = |v i x| ^ q := by
              rw [← Real.rpow_add' (abs_nonneg _) (by linarith)]; congr 1; ring
      have hnorm_u : vecLpNorm p u = (vecLpNorm q v) ^ (q - 1) := by
        unfold vecLpNorm
        have hrew : ∀ i : Fin n, (fun x => |u i x| ^ p) = fun x => |v i x| ^ q := by
          intro i; funext x; dsimp only [u]
          rw [abs_mul]
          have h1 : |(if 0 ≤ v i x then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
          rw [h1, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (abs_nonneg _), hqm1, div_mul_cancel₀ _ hp_pos.ne']
        simp_rw [hrew]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => expR_abs_rpow_nonneg q (v i)), hqm1]
        congr 1; field_simp [hp_pos.ne', hq_pos.ne']
      have hAdj_u : lpNorm p (opTqAdj q u) ≤ C * vecLpNorm p u := by
        have h1 := hAdj u
        rw [← hvec_pow u] at h1
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hlp_nn _) _) h1 (one_div_pos.mpr hp_pos).le
        rw [← Real.rpow_mul (hlp_nn _), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
          Real.mul_rpow (Real.rpow_nonneg hC p) (Real.rpow_nonneg (hvec_nn u) p),
          ← Real.rpow_mul hC, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
          ← Real.rpow_mul (hvec_nn u), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow
        exact hpow
      have hbound : (vecLpNorm q v) ^ q ≤ C * lpNorm q h * (vecLpNorm q v) ^ (q - 1) := by
        calc (vecLpNorm q v) ^ q
            = ∑ i : Fin n, expR (fun x => u i x * v i x) := hpair.symm
          _ = expR (fun x => opTqAdj q u x * h x) := (pairing_TqAdj_eq_Tq q u h).symm
          _ ≤ lpNorm p (opTqAdj q u) * lpNorm q h := scalar_holder_pairing hp_pos hq_pos hpq _ _
          _ ≤ (C * vecLpNorm p u) * lpNorm q h := mul_le_mul_of_nonneg_right hAdj_u (hlp_nn h)
          _ = C * lpNorm q h * (vecLpNorm q v) ^ (q - 1) := by rw [hnorm_u]; ring
      have hqm1_pos : 0 < (vecLpNorm q v) ^ (q - 1) := Real.rpow_pos_of_pos hv_pos _
      have hpow_split : (vecLpNorm q v) ^ q = vecLpNorm q v * (vecLpNorm q v) ^ (q - 1) := by
        conv_lhs => arg 2; rw [show q = 1 + (q - 1) by ring]
        rw [Real.rpow_add hv_pos, Real.rpow_one]
      rw [hpow_split] at hbound
      nlinarith [hqm1_pos, hbound]

/-- **Main Theorem (Dimension-Free Critical Fractional Hypercube Sobolev Inequality):**
For every `q ∈ (2, ∞)` with conjugate `p = q / (q - 1) ∈ (1, 2)`, under
`DirectSumBMOInterpolationHyp q M_q`, every `f : Cube n → ℝ` satisfies
```
‖L^{1/p} f‖_p^p ≤ (1 + M_q)^p · ∑_{i=1}^n ‖D_i f‖_p^p.
``` -/
theorem critical_fractional_sobolev {p q M_q : ℝ} (hp : 1 < p) (hq : 2 < q)
    (hpq : 1 / p + 1 / q = 1) (hint : DirectSumBMOInterpolationHyp q M_q)
    {n : ℕ} (f : Cube n → ℝ) :
    (lpNorm p (numberOpPow (1 / p) f)) ^ p ≤
      (1 + M_q) ^ p * ∑ i : Fin n, (lpNorm p (coordDeriv i f)) ^ p := by
  have hC : 0 ≤ 1 + M_q := by linarith [hint.nonneg]
  have hAdj := (banach_duality_Tq_iff_adjoint (n := n) hp (by linarith) hpq hC).mp
    (fun h => T_q_strong_type hq.le hint h)
  have hgrad := hAdj (fun i => coordDeriv i f)
  have heq : opTqAdj q (fun i => coordDeriv i f) = numberOpPow (1 / p) f :=
    funext (opTqAdj_grad_eq_numberOpPow hpq f)
  rwa [heq] at hgrad

/-- **Corollary (Strong-`L^p` Conjecture A for Boolean Functions):**
For every Boolean function `f : Cube n → {-1, 1}` and `p ∈ (1, 2)` (`1/p + 1/q = 1`),
```
‖L^{1/p} f‖_p^p ≤ (1 + M_q)^p · I(f).
``` -/
theorem boolean_critical_sobolev {p q M_q : ℝ} (hp : 1 < p) (hq : 2 < q)
    (hpq : 1 / p + 1 / q = 1) (hint : DirectSumBMOInterpolationHyp q M_q)
    {n : ℕ} (f : Cube n → ℝ) (hbool : isBoolean f) :
    (lpNorm p (numberOpPow (1 / p) f)) ^ p ≤ (1 + M_q) ^ p * totalInfluence f := by
  have hp_pos : 0 < p := by linarith
  have hsum_I : ∑ i : Fin n, (lpNorm p (coordDeriv i f)) ^ p = totalInfluence f := by
    have hper_i : ∀ i : Fin n, (lpNorm p (coordDeriv i f)) ^ p =
        ∑ S : Finset (Fin n), if i ∈ S then (fhat f S) ^ 2 else 0 := by
      intro i
      unfold lpNorm
      rw [← Real.rpow_mul (expR_abs_rpow_nonneg p (coordDeriv i f)),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have hpow_eq : (fun x : Cube n => |coordDeriv i f x| ^ p) = fun x => (coordDeriv i f x) ^ 2 := by
        funext x; unfold coordDeriv
        rcases hbool x with h1 | h1 <;> rcases hbool (flipBit x i) with h2 | h2 <;>
          rw [h1, h2] <;> norm_num [Real.zero_rpow hp_pos.ne']
      rw [hpow_eq, parseval_R]
      refine Finset.sum_congr rfl fun S _ => by rw [fhat_coordDeriv]; split_ifs <;> simp
    simp_rw [hper_i]
    rw [Finset.sum_comm]
    unfold totalInfluence
    refine Finset.sum_congr rfl fun S _ => by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [← hsum_I]
  exact critical_fractional_sobolev hp hq hpq hint f

/-! ### Section 6: Exact `p = 1` Endpoint & Sharp Divergence Witnesses (0 External Hypotheses) -/

/-- Exact identity `L f(x) = ∑_i D_i f(x)` for all `f : Cube n → ℝ`. -/
lemma numberOp_eq_sum_coordDeriv {n : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    numberOp f x = ∑ i : Fin n, coordDeriv i f x := by
  have h1 : ∀ S : Finset (Fin n), fhat (fun y => ∑ i : Fin n, coordDeriv i f y) S = (S.card : ℝ) * fhat f S := by
    intro S
    change expR (fun y => (∑ i : Fin n, coordDeriv i f y) * chi S y) = (S.card : ℝ) * fhat f S
    have hrew : (fun y => (∑ i : Fin n, coordDeriv i f y) * chi S y) =
        fun y => ∑ i : Fin n, coordDeriv i f y * chi S y := by funext y; rw [Finset.sum_mul]
    rw [hrew, expR_sum]
    have hterm : ∀ i : Fin n, expR (fun y => coordDeriv i f y * chi S y) = if i ∈ S then fhat f S else 0 :=
      fun i => fhat_coordDeriv i f S
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [fourier_inv_R (fun y => ∑ i : Fin n, coordDeriv i f y) x]
  unfold numberOp
  exact Finset.sum_congr rfl fun S _ => by rw [h1 S]

/-- **Endpoint `p = 1` Sobolev Inequality (Exact Constant `1`):**
For every `f : Cube n → ℝ`, `‖L f‖_1 ≤ ∑_i ‖D_i f‖_1`, with exact equality `‖L f‖_1 = I(f)`
for every Boolean function `f : Cube n → {-1, 1}`. -/
theorem sobolev_endpoint_p1 {n : ℕ} (f : Cube n → ℝ) :
    l1Norm (numberOp f) ≤ ∑ i : Fin n, l1Norm (coordDeriv i f) := by
  unfold l1Norm
  rw [← expR_sum]
  unfold expR
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun x _ => ?_
  rw [numberOp_eq_sum_coordDeriv]
  exact Finset.abs_sum_le_sum_abs _ _

theorem boolean_endpoint_p1_eq {n : ℕ} (f : Cube n → ℝ) (hbool : isBoolean f) :
    l1Norm (numberOp f) = totalInfluence f := by
  have hpt : ∀ x : Cube n, |numberOp f x| = ∑ i : Fin n, (coordDeriv i f x) ^ 2 := by
    intro x
    rw [numberOp_eq_sum_coordDeriv]
    rcases hbool x with hfx | hfx
    · have hnn : ∀ i : Fin n, coordDeriv i f x = (coordDeriv i f x) ^ 2 := by
        intro i; unfold coordDeriv; rw [hfx]
        rcases hbool (flipBit x i) with h2 | h2 <;> rw [h2] <;> norm_num
      rw [Finset.sum_congr rfl fun i _ => hnn i]
      exact abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have hnp : ∀ i : Fin n, coordDeriv i f x = -((coordDeriv i f x) ^ 2) := by
        intro i; unfold coordDeriv; rw [hfx]
        rcases hbool (flipBit x i) with h2 | h2 <;> rw [h2] <;> norm_num
      rw [Finset.sum_congr rfl fun i _ => hnp i, Finset.sum_neg_distrib, abs_neg]
      exact abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold l1Norm
  simp_rw [hpt, expR_sum]
  have hper_i : ∀ i : Fin n, expR (fun x => (coordDeriv i f x) ^ 2) =
      ∑ S : Finset (Fin n), if i ∈ S then (fhat f S) ^ 2 else 0 := fun i => by
    rw [parseval_R]; refine Finset.sum_congr rfl fun S _ => by rw [fhat_coordDeriv]; split_ifs <;> simp
  simp_rw [hper_i]
  rw [Finset.sum_comm]
  unfold totalInfluence
  exact Finset.sum_congr rfl fun S _ => by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- Odd majority function `Maj_{2m + 1}(x) = +1` iff `|x|_+ ≥ m + 1`, else `-1`. -/
def oddMajority (m : ℕ) (x : Cube (2 * m + 1)) : ℝ :=
  if m + 1 ≤ (Finset.univ.filter (fun j : Fin (2 * m + 1) => x j = true)).card then 1 else -1

/-- **Sharp `q = 1` Endpoint Divergence of `T_q` on Odd Majority (`Maj_{2m + 1}`):**
While `‖Maj_{2m + 1}‖_1 = 1`, the `q = 1` vector operator `T_1 h = (D_1 L^{-1} h, …, D_n L^{-1} h)`
satisfies
```
‖T_1 (Maj_{2m + 1})‖_{ℓ^1(L^1)} ≥ (2m + 1) · C(2m, m) / 2^(2m) ≥ √(2m + 1) / 2 → ∞.
``` -/
theorem T1_majority_divergence (m : ℕ) :
    Real.sqrt ((2 * m + 1 : ℕ) : ℝ) / 2 ≤ vecLpNorm 1 (opTq 1 (oddMajority m)) := by
  set n := 2 * m + 1
  -- Step 1: ‖T_1 h‖_{ℓ^1(L^1)} = ∑ i, ‖D_i L^{-1} h‖_1 ≥ ∑ i, fhat (oddMajority m) {i}
  have hlower_deg1 : ∑ i : Fin n, fhat (oddMajority m) {i} ≤ vecLpNorm 1 (opTq 1 (oddMajority m)) := by
    unfold vecLpNorm
    simp only [div_one, Real.rpow_one]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcoeff : fhat (oddMajority m) {i} = expR (fun x => opTq 1 (oddMajority m) i x * chi {i} x) := by
      change _ = fhat (opTq 1 (oddMajority m) i) {i}
      unfold opTq
      rw [fhat_coordDeriv, if_pos (mem_singleton_self i), fhat_numberOpPow,
        if_neg (Finset.singleton_ne_empty i), Finset.card_singleton]
      norm_num
    rw [hcoeff]
    unfold expR
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun x _ => ?_
    have hchi_abs : |chi {i} x| = 1 := by unfold chi; rw [Finset.prod_singleton]; cases x i <;> simp [bitSign]
    calc opTq 1 (oddMajority m) i x * chi {i} x
        ≤ |opTq 1 (oddMajority m) i x * chi {i} x| := le_abs_self _
      _ = |opTq 1 (oddMajority m) i x| := by rw [abs_mul, hchi_abs, mul_one]
  -- Step 2: Exact degree-1 Fourier coefficient fhat (oddMajority m) {i} = C(2m, m) / 2^(2m)
  have hdeg1_exact : ∀ i : Fin n,
      fhat (oddMajority m) {i} = ((Nat.choose (2 * m) m : ℕ) : ℝ) / (2 : ℝ) ^ (2 * m) := by
    intro i
    have h1 : fhat (oddMajority m) {i} = expR (partialDeriv i (oddMajority m)) := by
      have := fhat_partialDeriv i (oddMajority m) ∅
      simp only [notMem_empty, ↓reduceIte, insert_empty_eq] at this
      rw [← this]; unfold fhat; congr 1; funext x; simp [chi]
    rw [h1]
    have hpt : ∀ x : Cube n,
        partialDeriv i (oddMajority m) x =
        if ((Finset.univ.erase i).filter (fun j => x j = true)).card = m then 1 else 0 := by
      intro x
      set rest := ((Finset.univ.erase i).filter (fun j => x j = true)).card
      have hw : ∀ b : Bool,
          (Finset.univ.filter (fun j : Fin n => Function.update x i b j = true)).card =
          rest + if b = true then 1 else 0 := by
        intro b
        have hsplit : (Finset.univ : Finset (Fin n)) = insert i (Finset.univ.erase i) :=
          (insert_erase (mem_univ i)).symm
        conv_lhs => rw [hsplit, Finset.filter_insert]
        have hrest_eq : (Finset.univ.erase i).filter (fun j => Function.update x i b j = true) =
            (Finset.univ.erase i).filter (fun j => x j = true) :=
          Finset.filter_congr fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
        rw [Function.update_self, hrest_eq]
        split_ifs with hb
        · rw [Finset.card_insert_of_notMem (fun h => notMem_erase i Finset.univ (mem_filter.mp h).1)]
        · rfl
      unfold partialDeriv oddMajority
      rw [hw true, hw false]
      simp only [↓reduceIte, Bool.false_eq_true, add_zero]
      by_cases hm : rest = m
      · rw [if_pos hm]
        have h1 : m + 1 ≤ rest + 1 := by omega
        have h2 : ¬ m + 1 ≤ rest := by omega
        rw [if_pos h1, if_neg h2]; norm_num
      · rw [if_neg hm]
        by_cases hlt : rest < m
        · have h1 : ¬ m + 1 ≤ rest + 1 := by omega
          have h2 : ¬ m + 1 ≤ rest := by omega
          rw [if_neg h1, if_neg h2]; norm_num
        · have h1 : m + 1 ≤ rest + 1 := by omega
          have h2 : m + 1 ≤ rest := by omega
          rw [if_pos h1, if_pos h2]; norm_num
    unfold expR
    simp_rw [hpt, Finset.sum_boole]
    -- Count x ∈ Cube (2m+1) with rest = m: equals 2 * C(2m, m)
    have hcard :
        (Finset.univ.filter (fun x : Cube n =>
          ((Finset.univ.erase i).filter (fun j => x j = true)).card = m)).card =
        2 * Nat.choose (2 * m) m := by
      have hbij :
          (Finset.univ.filter (fun x : Cube n =>
            ((Finset.univ.erase i).filter (fun j => x j = true)).card = m)).card =
          ((Finset.univ : Finset Bool) ×ˢ ((Finset.univ.erase i).powersetCard m)).card := by
        refine Finset.card_bij
          (fun x _ => (x i, (Finset.univ.erase i).filter (fun j => x j = true))) ?_ ?_ ?_
        · intro x hx; rw [mem_filter] at hx; rw [mem_product, mem_powersetCard]
          exact ⟨mem_univ _, filter_subset _ _, hx.2⟩
        · intro x₁ _ x₂ _ heq
          have ha := congrArg Prod.fst heq; have hb := congrArg Prod.snd heq
          funext j; by_cases hji : j = i
          · subst hji; exact ha
          · have hiff : x₁ j = true ↔ x₂ j = true := by
              simpa [mem_filter, mem_erase, hji] using congrArg (fun S => j ∈ S) hb
            cases hx1 : x₁ j <;> cases hx2 : x₂ j <;> simp_all
        · intro p hp
          rw [mem_product, mem_powersetCard] at hp
          refine ⟨fun j => if j = i then p.1 else decide (j ∈ p.2), ?_, ?_⟩
          · rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
            have heq : (Finset.univ.erase i).filter (fun j => (if j = i then p.1 else decide (j ∈ p.2)) = true) = p.2 := by
              ext j; simp only [mem_filter, mem_erase]
              constructor
              · rintro ⟨⟨hne, _⟩, hj⟩; simpa [hne] using hj
              · intro hj; have hne := (mem_erase.mp (hp.2.1 hj)).1; exact ⟨⟨hne, mem_univ j⟩, by simp [hne, hj]⟩
            rw [heq, hp.2.2]
          · ext
            · simp
            · simp only [mem_filter, mem_erase]
              constructor
              · rintro ⟨⟨hne, _⟩, hj⟩; simpa [hne] using hj
              · intro hj; have hne := (mem_erase.mp (hp.2.1 hj)).1; exact ⟨⟨hne, mem_univ _⟩, by simp [hne, hj]⟩
      rw [hbij, card_product, card_powersetCard, card_erase_of_mem (mem_univ i), card_fin]
      simp [n]
    rw [hcard]
    push_cast
    have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (2 * m) := by dsimp only [n]; rw [pow_succ]; ring
    rw [h2pow]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
    field_simp [h2pos.ne']
  -- Step 3: Elementary lower bound 4^(2m) ≤ (4m + 1) * C(2m, m)^2 ≤ 4 * (2m + 1) * C(2m, m)^2
  have htight : ∀ r : ℕ, 4 ^ (2 * r) ≤ (4 * r + 1) * (Nat.choose (2 * r) r) ^ 2 := by
    intro r; induction r with
    | zero => norm_num
    | succ j ihj =>
      have hrec_j : (j + 1) * Nat.choose (2 * (j + 1)) (j + 1) = 2 * (2 * j + 1) * Nat.choose (2 * j) j := by
        have h2 := Nat.choose_succ_succ (2 * j + 1) j
        have hsym : Nat.choose (2 * j + 1) (j + 1) = Nat.choose (2 * j + 1) j := by
          have := Nat.choose_symm (show j ≤ 2 * j + 1 by omega)
          have hsub : 2 * j + 1 - j = j + 1 := by omega
          rwa [hsub] at this
        have h3 : Nat.choose (2 * (j + 1)) (j + 1) = 2 * Nat.choose (2 * j + 1) j := by
          have : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
          rw [this, h2, hsym]; ring
        have hpas : ∀ a b : ℕ, b < a → a * Nat.choose (a - 1) b = (a - b) * Nat.choose a b := by
          intro a b hb
          cases b with
          | zero => simp
          | succ t =>
            have ha : a = (a - 1) + 1 := by omega
            have hp : Nat.choose a (t + 1) = Nat.choose (a - 1) t + Nat.choose (a - 1) (t + 1) := by
              conv_lhs => rw [ha, Nat.choose_succ_succ]
            have hs := Nat.choose_succ_right_eq (a - 1) t
            have hsub : a - (t + 1) = a - 1 - t := by omega
            rw [hsub, hp, mul_add]
            have hc : (a - 1 - t) * Nat.choose (a - 1) t = (t + 1) * Nat.choose (a - 1) (t + 1) := by linarith
            rw [hc]
            have hadd : t + 1 + (a - 1 - t) = a := by omega
            calc a * Nat.choose (a - 1) (t + 1) = (t + 1 + (a - 1 - t)) * Nat.choose (a - 1) (t + 1) := by rw [hadd]
              _ = _ := by ring
        have h4 := hpas (2 * j + 1) j (by omega)
        have hsub1 : 2 * j + 1 - 1 = 2 * j := by omega
        have hsub2 : 2 * j + 1 - j = j + 1 := by omega
        rw [hsub1, hsub2] at h4
        rw [h3]; nlinarith
      have h4pow : 4 ^ (2 * (j + 1)) = 16 * 4 ^ (2 * j) := by
        rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]; ring
      have hmul_sq : (j + 1) ^ 2 * 4 ^ (2 * (j + 1)) ≤
          (j + 1) ^ 2 * ((4 * (j + 1) + 1) * (Nat.choose (2 * (j + 1)) (j + 1)) ^ 2) := by
        rw [h4pow]
        have h1 : (j + 1) ^ 2 * (16 * 4 ^ (2 * j)) ≤ (j + 1) ^ 2 * (16 * ((4 * j + 1) * (Nat.choose (2 * j) j) ^ 2)) := by
          nlinarith [ihj]
        have h2 : (j + 1) ^ 2 * ((4 * (j + 1) + 1) * (Nat.choose (2 * (j + 1)) (j + 1)) ^ 2) =
            (4 * j + 5) * (2 * (2 * j + 1) * Nat.choose (2 * j) j) ^ 2 := by
          calc (j + 1) ^ 2 * ((4 * (j + 1) + 1) * (Nat.choose (2 * (j + 1)) (j + 1)) ^ 2)
              = (4 * j + 5) * ((j + 1) * Nat.choose (2 * (j + 1)) (j + 1)) ^ 2 := by ring
            _ = (4 * j + 5) * (2 * (2 * j + 1) * Nat.choose (2 * j) j) ^ 2 := by rw [hrec_j]
        rw [h2]
        have hpoly : (j + 1) ^ 2 * (16 * (4 * j + 1)) ≤ (4 * j + 5) * (2 * (2 * j + 1)) ^ 2 := by nlinarith
        have hstep : (j + 1) ^ 2 * (16 * ((4 * j + 1) * (Nat.choose (2 * j) j) ^ 2)) ≤
            (4 * j + 5) * (2 * (2 * j + 1) * Nat.choose (2 * j) j) ^ 2 := by
          calc (j + 1) ^ 2 * (16 * ((4 * j + 1) * (Nat.choose (2 * j) j) ^ 2))
              = ((j + 1) ^ 2 * (16 * (4 * j + 1))) * (Nat.choose (2 * j) j) ^ 2 := by ring
            _ ≤ ((4 * j + 5) * (2 * (2 * j + 1)) ^ 2) * (Nat.choose (2 * j) j) ^ 2 :=
                Nat.mul_le_mul_right _ hpoly
            _ = (4 * j + 5) * (2 * (2 * j + 1) * Nat.choose (2 * j) j) ^ 2 := by ring
        exact h1.trans hstep
      exact Nat.le_of_mul_le_mul_left hmul_sq (by positivity : 0 < (j + 1) ^ 2)
  have hcentral_sq : 4 ^ (2 * m) ≤ 4 * (2 * m + 1) * (Nat.choose (2 * m) m) ^ 2 := by
    have ht := htight m
    have : 4 * m + 1 ≤ 4 * (2 * m + 1) := by omega
    nlinarith
  -- Combine Steps 1, 2, 3
  have hsum_deg1 : ∑ i : Fin n, fhat (oddMajority m) {i} =
      (n : ℝ) * ((Nat.choose (2 * m) m : ℕ) : ℝ) / (2 : ℝ) ^ (2 * m) := by
    simp_rw [hdeg1_exact, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_assoc]
  have hsq_real : ((2 : ℝ) ^ (2 * m)) ^ 2 ≤ 4 * (n : ℝ) * (((Nat.choose (2 * m) m : ℕ) : ℝ)) ^ 2 := by
    have h4 : (4 : ℕ) ^ (2 * m) = (2 ^ (2 * m)) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 (2 * m), pow_mul]
    rw [h4] at hcentral_sq
    exact_mod_cast hcentral_sq
  have hsqrt_le : Real.sqrt (n : ℝ) / 2 ≤
      (n : ℝ) * ((Nat.choose (2 * m) m : ℕ) : ℝ) / (2 : ℝ) ^ (2 * m) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
    rw [div_le_div_iff₀ (by norm_num) h2pos]
    have hsq_both : (Real.sqrt (n : ℝ) * (2 : ℝ) ^ (2 * m)) ^ 2 ≤
        (2 * ((n : ℝ) * ((Nat.choose (2 * m) m : ℕ) : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      nlinarith [hsq_real, hn_pos]
    have hnn1 : 0 ≤ Real.sqrt (n : ℝ) * (2 : ℝ) ^ (2 * m) := by positivity
    have hnn2 : 0 ≤ 2 * ((n : ℝ) * ((Nat.choose (2 * m) m : ℕ) : ℝ)) := by positivity
    have habs := sq_le_sq.mp hsq_both
    rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2] at habs
    linarith
  exact hsqrt_le.trans (hsum_deg1 ▸ hlower_deg1)

/-- **Sharp Failure of `T_q^* : ℓ^q(L^q) → L^q` for `q > 2` (Coordinator Audit Check):**
On the coordinate-sign test vector `u_i(x) = x_i`, `∑_i ‖u_i‖_q^q = n`, while
`T_q^* u(x) = ∑_i x_i`, so `‖T_q^* u‖_q^q ≥ ‖T_q^* u‖_2^q = n^{q/2} = n^{q/2 - 1} · ∑_i ‖u_i‖_q^q`,
diverging as `n → ∞` for every `q > 2`. -/
theorem adjoint_lq_divergence {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 2 ≤ q) :
    let u : Fin n → Cube n → ℝ := fun i x => bitSign (x i)
    (n : ℝ) ^ (q / 2 - 1) * (∑ i : Fin n, (lpNorm q (u i)) ^ q) ≤ (lpNorm q (opTqAdj q u)) ^ q := by
  intro u
  have hq_pos : 0 < q := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- Each u_i has ‖u_i‖_q^q = 1, so ∑_i ‖u_i‖_q^q = n
  have hsum_u : ∑ i : Fin n, (lpNorm q (u i)) ^ q = (n : ℝ) := by
    have hper : ∀ i : Fin n, (lpNorm q (u i)) ^ q = 1 := fun i => by
      unfold lpNorm
      rw [← Real.rpow_mul (expR_abs_rpow_nonneg q (u i)),
        one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      have h1 : (fun x : Cube n => |u i x| ^ q) = fun _ => 1 := by
        funext x; dsimp only [u]; cases x i <;> simp [bitSign]
      rw [h1, expR_const]
    simp [hper]
  -- Compute opTqAdj q u = ∑_i chi {i}
  have hadj_eq : opTqAdj q u = fun x => ∑ i : Fin n, chi {i} x := by
    funext x; unfold opTqAdj
    refine Finset.sum_congr rfl fun i _ => ?_
    have hui : u i = chi {i} := by funext y; dsimp only [u]; unfold chi; simp
    have hder : coordDeriv i (u i) = chi {i} := by
      rw [hui]; funext y; unfold coordDeriv chi flipBit
      simp only [Finset.prod_singleton, Function.update_self]
      cases y i <;> (simp only [Bool.not_false, Bool.not_true, bitSign, ↓reduceIte]; norm_num)
    rw [hder, fourier_inv_R (numberOpPow (-(1 / q)) (chi {i})) x]
    have hcoeff : ∀ S : Finset (Fin n),
        fhat (numberOpPow (-(1 / q)) (chi {i})) S = if S = {i} then 1 else 0 := by
      intro S
      rw [fhat_numberOpPow]
      have hchi : fhat (chi {i}) S = if S = {i} then 1 else 0 := by
        unfold fhat; rw [chi_orthog]
        by_cases h : S = {i}
        · rw [if_pos h.symm, if_pos h]
        · rw [if_neg (Ne.symm h), if_neg h]
      rw [hchi]
      by_cases hSi : S = {i}
      · subst hSi; simp
      · simp [hSi]
    simp_rw [hcoeff]
    simp
  -- ‖∑_i chi {i}‖_2 = √n, and ‖·‖_2 ≤ ‖·‖_q
  have hl2 : l2Norm (opTqAdj q u) = Real.sqrt (n : ℝ) := by
    rw [hadj_eq]; unfold l2Norm; rw [parseval_R]
    congr 1
    have hf : ∀ S : Finset (Fin n), fhat (fun x => ∑ i : Fin n, chi {i} x) S = if S.card = 1 then 1 else 0 := by
      intro S
      unfold fhat
      have hrew : (fun x => (∑ i : Fin n, chi {i} x) * chi S x) = fun x => ∑ i : Fin n, chi {i} x * chi S x := by
        funext x; rw [Finset.sum_mul]
      rw [hrew, expR_sum]
      simp_rw [chi_orthog]
      by_cases hc : S.card = 1
      · rcases Finset.card_eq_one.mp hc with ⟨i₀, rfl⟩
        rw [if_pos hc, Finset.sum_eq_single i₀]
        · simp
        · intro i _ hne; rw [if_neg]; intro h; exact hne (Finset.singleton_injective h)
        · intro h; exact absurd (mem_univ i₀) h
      · rw [if_neg hc]; refine Finset.sum_eq_zero fun i _ => ?_
        rw [if_neg]; intro h; exact hc (by rw [← h, Finset.card_singleton])
    simp_rw [hf]
    have hpow1 : ∑ S : Finset (Fin n), (if S.card = 1 then (1 : ℝ) else 0) ^ 2 =
        ((Finset.univ : Finset (Fin n)).powersetCard 1).card := by
      have hfilt : (Finset.univ : Finset (Fin n)).powersetCard 1 =
          (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = 1) := by
        ext S; simp [mem_powersetCard]
      rw [hfilt, ← Finset.sum_boole]
      refine Finset.sum_congr rfl fun S _ => by split_ifs <;> norm_num
    rw [hpow1, Finset.card_powersetCard, Finset.card_fin, Nat.choose_one_right]
  have hle := l2Norm_le_lpNorm hq (opTqAdj q u)
  rw [hl2] at hle
  have hpow := Real.rpow_le_rpow (Real.sqrt_nonneg _) hle hq_pos.le
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le,
    show (1 / 2 : ℝ) * q = q / 2 by ring] at hpow
  rw [hsum_u]
  have hn_mul : (n : ℝ) ^ (q / 2 - 1) * (n : ℝ) = (n : ℝ) ^ (q / 2) := by
    conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  rw [hn_mul]
  exact hpow

#print axioms T_z_coord_factorization
#print axioms T_z_isometry_half
#print axioms S_z_contraction_half
#print axioms constant_mode_lq_bound
#print axioms T_q_strong_type
#print axioms banach_duality_Tq_iff_adjoint
#print axioms critical_fractional_sobolev
#print axioms boolean_critical_sobolev
#print axioms sobolev_endpoint_p1
#print axioms boolean_endpoint_p1_eq
#print axioms T1_majority_divergence
#print axioms adjoint_lq_divergence

end Standalone.CriticalFractionalSobolev
