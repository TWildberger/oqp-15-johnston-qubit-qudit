/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
import OQP38PeresHorodecki

/-!
# Proof Module for Johnston $2 \times (k + 2)$ Qubit-Qudit Spectral & Block-Embedding Theorems (`JohnstonProofs.lean`)

Establishes unconditionally over stock Mathlib `v4.36.0` (`0 sorry`, `0 native_decide`):
1. General $n \times m$ implication `IsAbsolutelySeparable → IsAbsolutelyPPT`.
2. Direct-sum Bell unitary `johnstonBell k = vaddBell ⊕ I_{2k}` on $\mathbb{C}^2 \otimes \mathbb{C}^{k+2}$,
   its $4 \times 4$ partial-transpose compression identity, and Nathaniel Johnston's general
   $2 \times (k + 2)$ qubit-qudit spectral necessity bound
   $d(0, 0) \le d(1, 0) + 2\sqrt{d(0, 1)\,d(1, 1)}$ ([Jo13, Theorem 1]).
3. Qudit density-matrix zero-padding, $2 \times (k + 2)$ Kronecker block-embedding lifting, and the
   exact block-embedded Peres–Horodecki equivalence `IsSeparable (embedTwoQubit k ρ₄) ↔ IsPPT (embedTwoQubit k ρ₄)`.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace JohnstonProofs

noncomputable section

abbrev Idx4 := Fin 2 × Fin 2
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev Mat4 := Matrix Idx4 Idx4 ℂ
abbrev Idx2K (k : ℕ) := Fin 2 × Fin (k + 2)
abbrev Mat2K (k : ℕ) := Matrix (Idx2K k) (Idx2K k) ℂ

def IsDensityMatrixJ {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

def partialTransposeJ {n m : Type*} (ρ : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun i j => ρ (i.1, j.2) (j.1, i.2)

def IsPPTJ {n m : Type*} [Fintype n] [Fintype m] (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  (partialTransposeJ ρ).PosSemidef

def IsSeparableJ {n m : Type*} [Fintype n] [Fintype m] (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (α : Fin r → Matrix n n ℂ) (β : Fin r → Matrix m m ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsDensityMatrixJ (α i)) ∧
      (∀ i, IsDensityMatrixJ (β i)) ∧ ρ = ∑ i, p i • (α i ⊗ₖ β i)

def IsAbsolutelySeparableJ {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (n × m) ℂ, IsSeparableJ (U * ρ * star U)

def IsAbsolutelyPPTJ {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (n × m) ℂ, IsPPTJ (U * ρ * star U)

def embedTwoQubitJ (k : ℕ) (ρ₄ : Mat4) : Mat2K k :=
  fun i j =>
    if hi : i.2.val < 2 then
      if hj : j.2.val < 2 then
        ρ₄ (i.1, ⟨i.2.val, hi⟩) (j.1, ⟨j.2.val, hj⟩)
      else 0
    else 0

/-! ## Section 1: General Separability → PPT & Finite-Index Subspace Summation Lemmas -/

theorem isPPT_of_isSeparableJ {n m : Type*} [Fintype n] [Fintype m]
    {ρ : Matrix (n × m) (n × m) ℂ} (h : IsSeparableJ ρ) : IsPPTJ ρ := by
  obtain ⟨r, p, α, β, hp, -, hα, hβ, rfl⟩ := h
  have hpt : partialTransposeJ (∑ i, p i • (α i ⊗ₖ β i)) = ∑ i, p i • (α i ⊗ₖ (β i)ᵀ) := by
    ext x y
    simp [partialTransposeJ, Matrix.sum_apply]
  rw [IsPPTJ, hpt]
  exact Matrix.posSemidef_sum _ fun i _ => ((hα i).1.kronecker (hβ i).1.transpose).smul (hp i)

theorem isAbsolutelyPPT_of_isAbsolutelySeparableJ {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {ρ : Matrix (n × m) (n × m) ℂ}
    (h : IsAbsolutelySeparableJ ρ) : IsAbsolutelyPPTJ ρ :=
  fun U hU => isPPT_of_isSeparableJ (h U hU)

private lemma unitary_star_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    star U ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simpa using Matrix.mem_unitaryGroup_iff'.mp hU

private lemma fin_zero_val (k : ℕ) : ((0 : Fin (k + 2)) : ℕ) = 0 := rfl

private lemma fin_one_val (k : ℕ) : ((1 : Fin (k + 2)) : ℕ) = 1 := by
  change 1 % (k + 2) = 1
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_zero_lt_two (k : ℕ) : ((0 : Fin (k + 2)) : ℕ) < 2 := by
  rw [fin_zero_val]; omega

private lemma fin_one_lt_two (k : ℕ) : ((1 : Fin (k + 2)) : ℕ) < 2 := by
  rw [fin_one_val]; omega

private lemma fin_zero_ne_one (k : ℕ) : (0 : Fin (k + 2)) ≠ (1 : Fin (k + 2)) := by
  intro h
  have hv := congrArg Fin.val h
  rw [fin_zero_val, fin_one_val] at hv
  omega

private def embFin2 (k : ℕ) (j : Fin 2) : Fin (k + 2) :=
  ⟨j.val, by omega⟩

private lemma embFin2_zero (k : ℕ) : embFin2 k 0 = 0 :=
  Fin.ext rfl

private lemma embFin2_one (k : ℕ) : embFin2 k 1 = 1 :=
  Fin.ext (fin_one_val k).symm

private lemma embFin2_lt (k : ℕ) (j : Fin 2) : (embFin2 k j).val < 2 :=
  j.isLt

@[simp]
private lemma mk_embFin2_val (k : ℕ) (j : Fin 2) (h : (embFin2 k j).val < 2) :
    (⟨(embFin2 k j).val, h⟩ : Fin 2) = j :=
  Fin.ext rfl

private def embed4 (k : ℕ) (q : Idx4) : Idx2K k :=
  (q.1, embFin2 k q.2)

private lemma embed4_00 (k : ℕ) : embed4 k (0, 0) = (0, 0) :=
  Prod.ext rfl (embFin2_zero k)

private lemma embed4_01 (k : ℕ) : embed4 k (0, 1) = (0, 1) :=
  Prod.ext rfl (embFin2_one k)

private lemma embed4_10 (k : ℕ) : embed4 k (1, 0) = (1, 0) :=
  Prod.ext rfl (embFin2_zero k)

private lemma embed4_11 (k : ℕ) : embed4 k (1, 1) = (1, 1) :=
  Prod.ext rfl (embFin2_one k)

/-- Any sum over `Fin (k + 2)` vanishing outside `{0, 1}` collapses to `g 0 + g 1`. -/
private lemma sum_fin_lt2_eq (k : ℕ) (g : Fin (k + 2) → ℂ)
    (hzero : ∀ x : Fin (k + 2), ¬ x.val < 2 → g x = 0) :
    (∑ x : Fin (k + 2), g x) = g 0 + g 1 := by
  have hsub : (∑ x ∈ ({0, 1} : Finset (Fin (k + 2))), g x) = ∑ x : Fin (k + 2), g x := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x _ hx
    apply hzero x
    intro hlt
    apply hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have h01 : x.val = 0 ∨ x.val = 1 := by omega
    rcases h01 with h0 | h1
    · left; exact Fin.ext h0
    · right; exact Fin.ext (h1.trans (fin_one_val k).symm)
  rw [← hsub, Finset.sum_pair (fin_zero_ne_one k)]

/-- Any sum over `Fin 2 × Fin (k + 2)` vanishing when `p.2.val ≥ 2` collapses to the 4D `Idx4` sum. -/
private lemma sum_idx2k_lt2_eq (k : ℕ) (f : Idx2K k → ℂ)
    (hzero : ∀ p : Idx2K k, ¬ p.2.val < 2 → f p = 0) :
    (∑ p : Idx2K k, f p) = ∑ q : Idx4, f (embed4 k q) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
  have h0 : (∑ b : Fin (k + 2), f (0, b)) = f (0, 0) + f (0, 1) :=
    sum_fin_lt2_eq k (fun b => f (0, b)) (fun b hb => hzero (0, b) hb)
  have h1 : (∑ b : Fin (k + 2), f (1, b)) = f (1, 0) + f (1, 1) :=
    sum_fin_lt2_eq k (fun b => f (1, b)) (fun b hb => hzero (1, b) hb)
  rw [h0, h1, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [embed4_00, embed4_01, embed4_10, embed4_11]

/-! ## Section 2: $4 \times 4$ Compression of Partial Transpose & PSD Operators -/

private def compress4 (k : ℕ) (M : Mat2K k) : Mat4 :=
  fun qi qj => M (embed4 k qi) (embed4 k qj)

private lemma compress4_partialTranspose (k : ℕ) (M : Mat2K k) :
    compress4 k (partialTransposeJ M) = partialTransposeJ (compress4 k M) := rfl

private lemma compress4_embedTwoQubit (k : ℕ) (ρ₄ : Mat4) :
    compress4 k (embedTwoQubitJ k ρ₄) = ρ₄ := by
  ext qi qj
  simp only [compress4, embedTwoQubitJ, embed4, embFin2_lt, ↓reduceDIte, mk_embFin2_val]

private lemma posSemidef_compress4 (k : ℕ) {A : Mat2K k} (hA : A.PosSemidef) :
    (compress4 k A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, ?_⟩
  · ext qi qj
    have hH := congrFun (congrFun hA.1 (embed4 k qi)) (embed4 k qj)
    simpa [compress4] using hH
  · intro w
    let v : Idx2K k → ℂ := fun p =>
      if hp : p.2.val < 2 then w (p.1, ⟨p.2.val, hp⟩) else 0
    have hv_emb : ∀ q : Idx4, v (embed4 k q) = w q := by
      intro q
      dsimp only [v, embed4]
      have hlt : (embFin2 k q.2).val < 2 := embFin2_lt k q.2
      simp only [hlt, ↓reduceDIte, mk_embFin2_val]
    have hv_out : ∀ p : Idx2K k, ¬ p.2.val < 2 → v p = 0 := by
      intro p hp
      dsimp only [v]
      simp only [hp, ↓reduceDIte]
    have hinner : ∀ q : Idx4, (A *ᵥ v) (embed4 k q) = ((compress4 k A) *ᵥ w) q := by
      intro q
      simp only [mulVec, dotProduct]
      rw [sum_idx2k_lt2_eq k (fun p => A (embed4 k q) p * v p)]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [hv_emb]
        rfl
      · intro p hp
        rw [hv_out p hp, mul_zero]
    have houter : star v ⬝ᵥ (A *ᵥ v) = star w ⬝ᵥ ((compress4 k A) *ᵥ w) := by
      simp only [dotProduct, Pi.star_apply]
      rw [sum_idx2k_lt2_eq k (fun p => star (v p) * (A *ᵥ v) p)]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [hv_emb, hinner]
      · intro p hp
        rw [hv_out p hp, star_zero, zero_mul]
    rw [← houter]
    exact hA.2 v

/-! ## Section 3: Direct-Sum Bell Unitary & Johnston $2 \times (k + 2)$ Spectral Necessity -/

private def invSqrt2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

private lemma invSqrt2_sq : invSqrt2 * invSqrt2 = (2 : ℂ)⁻¹ := by
  have h2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, h2]
  simpa [invSqrt2] using congrArg (Complex.ofReal) hr

private lemma invSqrt2_pow_two : invSqrt2 ^ 2 = (2 : ℂ)⁻¹ := by
  rw [sq, invSqrt2_sq]

private lemma star_invSqrt2 : star invSqrt2 = invSqrt2 := by
  simp [invSqrt2]

private lemma conj_invSqrt2 : (starRingEnd ℂ) invSqrt2 = invSqrt2 := by
  simp [invSqrt2]

private def vaddDiag (μ₁ μ₂ μ₃ μ₄ : ℝ) : Mat4 :=
  Matrix.diagonal (fun p : Idx4 =>
    ((if p = (0, 0) then μ₁ else if p = (0, 1) then μ₂
      else if p = (1, 0) then μ₃ else μ₄ : ℝ) : ℂ))

private def vaddBell : Mat4 := fun i j =>
  if j = (0, 0) then (if i = (0, 0) ∨ i = (1, 1) then invSqrt2 else 0)
  else if j = (0, 1) then (if i = (0, 1) then 1 else 0)
  else if j = (1, 0) then (if i = (0, 0) then invSqrt2 else if i = (1, 1) then -invSqrt2 else 0)
  else (if i = (1, 0) then 1 else 0)

private lemma vaddBell_mul_star : vaddBell * star vaddBell = 1 := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [vaddBell, star_invSqrt2, invSqrt2_sq] <;> norm_num

/-- Direct-sum Bell unitary `vaddBell ⊕ I_{2k}` on $\mathbb{C}^2 \otimes \mathbb{C}^{k+2}$. -/
private def johnstonBell (k : ℕ) : Matrix (Idx2K k) (Idx2K k) ℂ :=
  fun i j =>
    if hi : i.2.val < 2 then
      if hj : j.2.val < 2 then
        vaddBell (i.1, ⟨i.2.val, hi⟩) (j.1, ⟨j.2.val, hj⟩)
      else 0
    else
      if j.2.val < 2 then 0
      else if i = j then 1 else 0

private lemma johnstonBell_lt_lt (k : ℕ) {i j : Idx2K k} (hi : i.2.val < 2) (hj : j.2.val < 2) :
    johnstonBell k i j = vaddBell (i.1, ⟨i.2.val, hi⟩) (j.1, ⟨j.2.val, hj⟩) := by
  dsimp only [johnstonBell]
  simp only [hi, hj, ↓reduceDIte]

private lemma johnstonBell_lt_not_lt (k : ℕ) {i j : Idx2K k} (hi : i.2.val < 2) (hj : ¬ j.2.val < 2) :
    johnstonBell k i j = 0 := by
  dsimp only [johnstonBell]
  simp only [hi, hj, ↓reduceDIte]

private lemma johnstonBell_not_lt_lt (k : ℕ) {i j : Idx2K k} (hi : ¬ i.2.val < 2) (hj : j.2.val < 2) :
    johnstonBell k i j = 0 := by
  dsimp only [johnstonBell]
  simp only [hi, hj, ↓reduceDIte, ↓reduceIte]

private lemma johnstonBell_not_lt_not_lt (k : ℕ) {i j : Idx2K k}
    (hi : ¬ i.2.val < 2) (hj : ¬ j.2.val < 2) :
    johnstonBell k i j = (if i = j then 1 else 0) := by
  dsimp only [johnstonBell]
  simp only [hi, hj, ↓reduceDIte, ↓reduceIte]

private lemma johnstonBell_emb_emb (k : ℕ) (qi qj : Idx4) :
    johnstonBell k (embed4 k qi) (embed4 k qj) = vaddBell qi qj := by
  rw [johnstonBell_lt_lt k (embFin2_lt k qi.2) (embFin2_lt k qj.2)]
  simp only [embed4, mk_embFin2_val]

private lemma johnstonBell_mem_unitary (k : ℕ) :
    johnstonBell k ∈ Matrix.unitaryGroup (Idx2K k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i.2.val < 2
  · by_cases hj : j.2.val < 2
    · rw [sum_idx2k_lt2_eq k]
      · let qi : Idx4 := (i.1, ⟨i.2.val, hi⟩)
        let qj : Idx4 := (j.1, ⟨j.2.val, hj⟩)
        have hi_eq : i = embed4 k qi := Prod.ext rfl (Fin.ext rfl)
        have hj_eq : j = embed4 k qj := Prod.ext rfl (Fin.ext rfl)
        have hsum : (∑ q : Idx4, johnstonBell k i (embed4 k q) *
            (star (johnstonBell k)) (embed4 k q) j) =
            (vaddBell * star vaddBell) qi qj := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
          rw [hi_eq, hj_eq, johnstonBell_emb_emb, johnstonBell_emb_emb]
        rw [hsum, vaddBell_mul_star, Matrix.one_apply]
        have heq_iff : (qi = qj) ↔ (i = j) := by
          constructor
          · intro h; rw [hi_eq, hj_eq, h]
          · intro h; subst h; rfl
        by_cases hij : i = j <;> simp [hij, heq_iff]
      · intro p hp
        rw [johnstonBell_lt_not_lt k hi hp, zero_mul]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ => ?_
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
      by_cases hp : p.2.val < 2
      · rw [johnstonBell_not_lt_lt k hj hp, star_zero, mul_zero]
      · rw [johnstonBell_lt_not_lt k hi hp, zero_mul]
  · by_cases hj : j.2.val < 2
    · have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
      simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ => ?_
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
      by_cases hp : p.2.val < 2
      · rw [johnstonBell_not_lt_lt k hi hp, zero_mul]
      · rw [johnstonBell_lt_not_lt k hj hp, star_zero, mul_zero]
    · rw [Finset.sum_eq_single i]
      · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
        rw [johnstonBell_not_lt_not_lt k hi hi, johnstonBell_not_lt_not_lt k hj hi]
        simp only [↓reduceIte, one_mul]
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji]
      · intro p _ hpi
        have hip : i ≠ p := Ne.symm hpi
        by_cases hp : p.2.val < 2
        · rw [johnstonBell_not_lt_lt k hi hp, zero_mul]
        · rw [johnstonBell_not_lt_not_lt k hi hp]
          simp only [hip, ↓reduceIte, zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

private lemma compress4_johnstonBell_conj_diag (k : ℕ) (d : Idx2K k → ℝ) :
    compress4 k (johnstonBell k * Matrix.diagonal (fun p => ((d p : ℝ) : ℂ)) * star (johnstonBell k)) =
      vaddBell * vaddDiag (d (0, 0)) (d (0, 1)) (d (1, 0)) (d (1, 1)) * star vaddBell := by
  ext qi qj
  dsimp only [compress4]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hcollapse : ∀ p : Idx2K k,
      (johnstonBell k * Matrix.diagonal (fun q => ((d q : ℝ) : ℂ))) (embed4 k qi) p *
        (star (johnstonBell k)) p (embed4 k qj) =
      johnstonBell k (embed4 k qi) p * ((d p : ℝ) : ℂ) *
        star (johnstonBell k (embed4 k qj) p) := by
    intro p
    rw [Matrix.mul_apply, Finset.sum_eq_single p]
    · simp
    · intro x _ hxp; simp [hxp]
    · intro hm; exact False.elim (hm (Finset.mem_univ p))
  simp_rw [hcollapse]
  rw [sum_idx2k_lt2_eq k]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [johnstonBell_emb_emb, johnstonBell_emb_emb, Matrix.mul_apply, Finset.sum_eq_single r]
    · rcases r with ⟨r1, r2⟩
      fin_cases r1 <;> fin_cases r2 <;>
        simp [vaddDiag, embed4_00, embed4_01, embed4_10, embed4_11]
    · intro y _ hy; simp [vaddDiag, hy]
    · intro hm; exact False.elim (hm (Finset.mem_univ r))
  · intro p hp
    rw [johnstonBell_lt_not_lt k (embFin2_lt k qi.2) hp, zero_mul, zero_mul]

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
private lemma vadd_bell_ppt_ineq
    (μ₁ μ₂ μ₃ μ₄ : ℝ)
    (h4 : 0 ≤ μ₄) (h34 : μ₄ ≤ μ₃) (h23 : μ₃ ≤ μ₂)
    (hPPT : (partialTransposeJ (vaddBell * vaddDiag μ₁ μ₂ μ₃ μ₄ * star vaddBell)).PosSemidef) :
    μ₁ ≤ μ₃ + 2 * Real.sqrt (μ₂ * μ₄) := by
  have hquad : ∀ a b : ℝ, 0 ≤ μ₂ * a ^ 2 - (μ₁ - μ₃) * a * b + μ₄ * b ^ 2 := by
    intro a b
    let v : Idx4 → ℂ := fun p =>
      if p = (0, 1) then (a : ℂ) else if p = (1, 0) then (-(b : ℂ)) else 0
    have hv : 0 ≤ (star v ⬝ᵥ (partialTransposeJ
        (vaddBell * vaddDiag μ₁ μ₂ μ₃ μ₄ * star vaddBell) *ᵥ v)).re :=
      (Complex.nonneg_iff.mp (hPPT.dotProduct_mulVec_nonneg v)).1
    have hvalC : star v ⬝ᵥ (partialTransposeJ
        (vaddBell * vaddDiag μ₁ μ₂ μ₃ μ₄ * star vaddBell) *ᵥ v) =
        ((μ₂ * a ^ 2 - (μ₁ - μ₃) * a * b + μ₄ * b ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, mulVec, partialTransposeJ, Matrix.mul_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        v, vaddBell, vaddDiag, star_invSqrt2, conj_invSqrt2]
      simp [conj_invSqrt2]
      ring_nf
      try simp only [invSqrt2_pow_two]
      push_cast
      ring
    have hval : (star v ⬝ᵥ (partialTransposeJ
        (vaddBell * vaddDiag μ₁ μ₂ μ₃ μ₄ * star vaddBell) *ᵥ v)).re =
        μ₂ * a ^ 2 - (μ₁ - μ₃) * a * b + μ₄ * b ^ 2 := by
      rw [hvalC]
      exact Complex.ofReal_re _
    linarith
  have h2_nn : 0 ≤ μ₂ := le_trans h4 (le_trans h34 h23)
  by_cases h2_zero : μ₂ = 0
  · have h3_zero : μ₃ = 0 := le_antisymm (le_trans h23 (le_of_eq h2_zero)) (le_trans h4 h34)
    have h4_zero : μ₄ = 0 := le_antisymm (le_trans h34 (le_of_eq h3_zero)) h4
    have hq11 := hquad 1 1
    rw [h2_zero, h3_zero, h4_zero] at hq11 ⊢
    simp only [zero_mul, Real.sqrt_zero, mul_zero, add_zero] at hq11 ⊢
    linarith
  · have h2_pos : 0 < μ₂ := lt_of_le_of_ne h2_nn (Ne.symm h2_zero)
    by_cases h4_zero : μ₄ = 0
    · have hq := hquad ((μ₁ - μ₃) / (2 * μ₂)) 1
      rw [h4_zero] at hq ⊢
      simp only [mul_zero, Real.sqrt_zero, add_zero]
      have hsimpl : μ₂ * ((μ₁ - μ₃) / (2 * μ₂)) ^ 2 - (μ₁ - μ₃) * ((μ₁ - μ₃) / (2 * μ₂)) * 1 +
          0 * 1 ^ 2 = -((μ₁ - μ₃) ^ 2 / (4 * μ₂)) := by
        field_simp [h2_zero]
        ring
      rw [hsimpl] at hq
      have hnum_le : (μ₁ - μ₃) ^ 2 ≤ 0 := by
        have hden : 0 < 4 * μ₂ := by linarith
        have hdiv_nonpos : (μ₁ - μ₃) ^ 2 / (4 * μ₂) ≤ 0 := by linarith
        exact (div_nonpos_iff.mp hdiv_nonpos).resolve_left (fun ⟨_, hd⟩ => by linarith) |>.1
      have hsq_nn : 0 ≤ (μ₁ - μ₃) ^ 2 := sq_nonneg _
      have hdiff0 : μ₁ - μ₃ = 0 := sq_eq_zero_iff.mp (le_antisymm hnum_le hsq_nn)
      linarith
    · have h4_pos : 0 < μ₄ := lt_of_le_of_ne h4 (Ne.symm h4_zero)
      have hq := hquad (Real.sqrt μ₄) (Real.sqrt μ₂)
      rw [Real.sq_sqrt h4, Real.sq_sqrt h2_nn] at hq
      have hprod_pos : 0 < Real.sqrt (μ₂ * μ₄) := Real.sqrt_pos.mpr (mul_pos h2_pos h4_pos)
      have hmul_sqrt : Real.sqrt μ₄ * Real.sqrt μ₂ = Real.sqrt (μ₂ * μ₄) := by
        rw [mul_comm, ← Real.sqrt_mul h2_nn]
      have hfactor : μ₂ * μ₄ - (μ₁ - μ₃) * Real.sqrt μ₄ * Real.sqrt μ₂ + μ₄ * μ₂ =
          Real.sqrt (μ₂ * μ₄) * (2 * Real.sqrt (μ₂ * μ₄) - (μ₁ - μ₃)) := by
        have h24 : μ₂ * μ₄ = Real.sqrt (μ₂ * μ₄) * Real.sqrt (μ₂ * μ₄) :=
          (Real.mul_self_sqrt (mul_nonneg h2_nn h4)).symm
        calc μ₂ * μ₄ - (μ₁ - μ₃) * Real.sqrt μ₄ * Real.sqrt μ₂ + μ₄ * μ₂
            = 2 * (μ₂ * μ₄) - (μ₁ - μ₃) * (Real.sqrt μ₄ * Real.sqrt μ₂) := by ring
          _ = 2 * (Real.sqrt (μ₂ * μ₄) * Real.sqrt (μ₂ * μ₄)) -
                (μ₁ - μ₃) * Real.sqrt (μ₂ * μ₄) := by rw [← h24, hmul_sqrt]
          _ = Real.sqrt (μ₂ * μ₄) * (2 * Real.sqrt (μ₂ * μ₄) - (μ₁ - μ₃)) := by ring
      rw [hfactor] at hq
      have hinner : 0 ≤ 2 * Real.sqrt (μ₂ * μ₄) - (μ₁ - μ₃) :=
        nonneg_of_mul_nonneg_right hq hprod_pos
      linarith

theorem johnston_qubit_qudit_spectral_necessity_proof
    (k : ℕ)
    (ρ : Mat2K k)
    (d : Idx2K k → ℝ)
    (hd_min : 0 ≤ d (1, 1))
    (hd_34 : d (1, 1) ≤ d (1, 0))
    (hd_23 : d (1, 0) ≤ d (0, 1))
    (_hd_12 : d (0, 1) ≤ d (0, 0))
    (hspec : ∃ V ∈ Matrix.unitaryGroup (Idx2K k) ℂ,
      ρ = V * Matrix.diagonal (fun p => ((d p : ℝ) : ℂ)) * star V)
    (h : IsAbsolutelyPPTJ ρ) :
    d (0, 0) ≤ d (1, 0) + 2 * Real.sqrt (d (0, 1) * d (1, 1)) := by
  obtain ⟨V, hV, rfl⟩ := hspec
  let D : Mat2K k := Matrix.diagonal (fun p => ((d p : ℝ) : ℂ))
  let U : Mat2K k := johnstonBell k * star V
  have hU : U ∈ Matrix.unitaryGroup (Idx2K k) ℂ :=
    Submonoid.mul_mem _ (johnstonBell_mem_unitary k) (unitary_star_mem hV)
  have hU_conj : U * (V * D * star V) * star U = johnstonBell k * D * star (johnstonBell k) := by
    have hV_unit : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
    dsimp only [U]
    rw [star_mul, star_star]
    calc (johnstonBell k * star V) * (V * D * star V) * (V * star (johnstonBell k))
        = johnstonBell k * (star V * V) * D * (star V * V) * star (johnstonBell k) := by
            simp only [Matrix.mul_assoc]
      _ = johnstonBell k * D * star (johnstonBell k) := by
            rw [hV_unit, Matrix.mul_one, Matrix.mul_one]
  have hPPT_raw : (partialTransposeJ (U * (V * D * star V) * star U)).PosSemidef := h U hU
  have hPPT_big : (partialTransposeJ (johnstonBell k * D * star (johnstonBell k))).PosSemidef := by
    rw [← hU_conj]
    exact hPPT_raw
  have hPPT_comp : (compress4 k (partialTransposeJ (johnstonBell k * D * star (johnstonBell k)))).PosSemidef :=
    posSemidef_compress4 k hPPT_big
  rw [compress4_partialTranspose, compress4_johnstonBell_conj_diag] at hPPT_comp
  exact vadd_bell_ppt_ineq (d (0, 0)) (d (0, 1)) (d (1, 0)) (d (1, 1)) hd_min hd_34 hd_23 hPPT_comp

/-! ## Section 4: $2 \times (k + 2)$ Block-Embedding Peres–Horodecki & Separability Lifting -/

private def embedQudit2 (k : ℕ) (B : Mat2) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ :=
  fun x y =>
    if hx : x.val < 2 then
      if hy : y.val < 2 then
        B ⟨x.val, hx⟩ ⟨y.val, hy⟩
      else 0
    else 0

private lemma embedQudit2_emb (k : ℕ) (B : Mat2) (i j : Fin 2) :
    embedQudit2 k B (embFin2 k i) (embFin2 k j) = B i j := by
  dsimp only [embedQudit2]
  have hi : (embFin2 k i).val < 2 := embFin2_lt k i
  have hj : (embFin2 k j).val < 2 := embFin2_lt k j
  simp only [hi, hj, ↓reduceDIte, mk_embFin2_val]

private lemma embedQudit2_not_lt_right (k : ℕ) (B : Mat2) (x : Fin (k + 2)) {y : Fin (k + 2)}
    (hy : ¬ y.val < 2) : embedQudit2 k B x y = 0 := by
  dsimp only [embedQudit2]
  by_cases hx : x.val < 2 <;> simp only [hx, hy, ↓reduceDIte]

private lemma embedQudit2_not_lt_left (k : ℕ) (B : Mat2) {x : Fin (k + 2)} (hx : ¬ x.val < 2)
    (y : Fin (k + 2)) : embedQudit2 k B x y = 0 := by
  dsimp only [embedQudit2]
  simp only [hx, ↓reduceDIte]

private lemma isDensityMatrix_embedQudit2 (k : ℕ) {B : Mat2} (hB : IsDensityMatrixJ B) :
    IsDensityMatrixJ (embedQudit2 k B) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hBp := Matrix.posSemidef_iff_dotProduct_mulVec.mp hB.1
    refine ⟨?_, ?_⟩
    · ext x y
      by_cases hx : x.val < 2 <;> by_cases hy : y.val < 2
      · have hxy := congrFun (congrFun hBp.1 ⟨x.val, hx⟩) ⟨y.val, hy⟩
        simpa [embedQudit2, hx, hy] using hxy
      · simp [embedQudit2, hx, hy]
      · simp [embedQudit2, hx, hy]
      · simp [embedQudit2, hx, hy]
    · intro v
      let w : Fin 2 → ℂ := fun j => v (embFin2 k j)
      have hinner : ∀ j : Fin 2, (embedQudit2 k B *ᵥ v) (embFin2 k j) = (B *ᵥ w) j := by
        intro j
        simp only [mulVec, dotProduct]
        rw [sum_fin_lt2_eq k]
        · rw [Fin.sum_univ_two, ← embFin2_zero k, ← embFin2_one k,
            embedQudit2_emb, embedQudit2_emb]
        · intro y hy
          rw [embedQudit2_not_lt_right k B (embFin2 k j) hy, zero_mul]
      have houter : star v ⬝ᵥ (embedQudit2 k B *ᵥ v) = star w ⬝ᵥ (B *ᵥ w) := by
        simp only [dotProduct, Pi.star_apply]
        rw [sum_fin_lt2_eq k]
        · rw [Fin.sum_univ_two]
          have h0 := hinner 0
          have h1 := hinner 1
          rw [embFin2_zero] at h0
          rw [embFin2_one] at h1
          simp [w, embFin2_zero, embFin2_one, h0, h1]
        · intro x hx
          have hrow0 : (embedQudit2 k B *ᵥ v) x = 0 := by
            simp only [mulVec, dotProduct]
            exact Finset.sum_eq_zero fun y _ => by
              rw [embedQudit2_not_lt_left k B hx y, zero_mul]
          rw [hrow0, mul_zero]
      rw [houter]
      exact hBp.2 w
  · simp only [Matrix.trace, Matrix.diag_apply]
    rw [sum_fin_lt2_eq k]
    · have hBtr : B.trace = B 0 0 + B 1 1 := by
        simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
      rw [← hB.2, hBtr, ← embFin2_zero k, ← embFin2_one k, embedQudit2_emb, embedQudit2_emb]
    · intro x hx
      exact embedQudit2_not_lt_left k B hx x

private lemma kronecker_embedQudit2 (k : ℕ) (A B : Mat2) :
    (A ⊗ₖ embedQudit2 k B) = embedTwoQubitJ k (A ⊗ₖ B) := by
  ext i j
  by_cases hi : i.2.val < 2 <;> by_cases hj : j.2.val < 2 <;>
    simp [Matrix.kroneckerMap_apply, embedQudit2, embedTwoQubitJ, hi, hj]

private lemma psd_mat2_trace_props {A : Mat2} (hA : A.PosSemidef) :
    0 ≤ A.trace.re ∧ ((A.trace.re : ℝ) : ℂ) = A.trace ∧ (A.trace.re = 0 → A = 0) := by
  have h0 := Complex.nonneg_iff.mp (hA.diag_nonneg (i := 0))
  have h1 := Complex.nonneg_iff.mp (hA.diag_nonneg (i := 1))
  have htr_eq : A.trace = A 0 0 + A 1 1 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have him : A.trace.im = 0 := by
    rw [htr_eq, Complex.add_im, h0.2.symm, h1.2.symm, add_zero]
  refine ⟨by rw [htr_eq, Complex.add_re]; linarith [h0.1, h1.1], Complex.ext rfl him.symm, ?_⟩
  intro hzero
  rw [htr_eq, Complex.add_re] at hzero
  have h0_re : (A 0 0).re = 0 := by linarith [h0.1, h1.1]
  have h1_re : (A 1 1).re = 0 := by linarith [h0.1, h1.1]
  have h00 : A 0 0 = 0 := Complex.ext h0_re h0.2.symm
  have h11 : A 1 1 = 0 := Complex.ext h1_re h1.2.symm
  ext i j
  fin_cases i
  · exact OQP38PeresHorodecki.posSemidef_row_eq_zero_of_diag_eq_zero hA h00 j
  · exact OQP38PeresHorodecki.posSemidef_row_eq_zero_of_diag_eq_zero hA h11 j

private lemma isDensityMatrixJ_single_zero :
    IsDensityMatrixJ (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) := by
  refine ⟨?_, Matrix.trace_single_eq_same _ _⟩
  rw [← Matrix.diagonal_single]
  exact Matrix.posSemidef_diagonal_iff.mpr fun j => by
    by_cases h : (0 : Fin 2) = j <;> simp [h]

private lemma isSeparable_of_isPPT_two_qubitJ
    (ρ : Mat4) (hρ : IsDensityMatrixJ ρ) (hPPT : IsPPTJ ρ) :
    IsSeparableJ ρ := by
  have hCone : OQP38PeresHorodecki.InSepCone ρ :=
    OQP38PeresHorodecki.inSepCone_of_isPPT2 ⟨hρ.1, hPPT⟩
  obtain ⟨r, X, Y, hX, hY, hsum⟩ := hCone
  let tx : Fin r → ℝ := fun i => ((X i).trace).re
  let ty : Fin r → ℝ := fun i => ((Y i).trace).re
  let p : Fin r → ℝ := fun i => tx i * ty i
  let α : Fin r → Mat2 := fun i =>
    if tx i = 0 then Matrix.single 0 0 1 else ((tx i)⁻¹ : ℝ) • X i
  let β : Fin r → Mat2 := fun i =>
    if ty i = 0 then Matrix.single 0 0 1 else ((ty i)⁻¹ : ℝ) • Y i
  have hX_props := fun i => psd_mat2_trace_props (hX i)
  have hY_props := fun i => psd_mat2_trace_props (hY i)
  have hα_dm : ∀ i, IsDensityMatrixJ (α i) := by
    intro i; dsimp only [α]
    by_cases h0 : tx i = 0
    · simp only [h0, ↓reduceIte]; exact isDensityMatrixJ_single_zero
    · simp only [h0, ↓reduceIte]
      refine ⟨(hX i).smul (inv_nonneg.mpr (hX_props i).1), ?_⟩
      rw [Matrix.trace_smul, ← (hX_props i).2.1, Complex.real_smul]
      exact_mod_cast inv_mul_cancel₀ h0
  have hβ_dm : ∀ i, IsDensityMatrixJ (β i) := by
    intro i; dsimp only [β]
    by_cases h0 : ty i = 0
    · simp only [h0, ↓reduceIte]; exact isDensityMatrixJ_single_zero
    · simp only [h0, ↓reduceIte]
      refine ⟨(hY i).smul (inv_nonneg.mpr (hY_props i).1), ?_⟩
      rw [Matrix.trace_smul, ← (hY_props i).2.1, Complex.real_smul]
      exact_mod_cast inv_mul_cancel₀ h0
  have hterm : ∀ i, p i • (α i ⊗ₖ β i) = X i ⊗ₖ Y i := by
    intro i
    by_cases hx0 : tx i = 0
    · simp [p, hx0, (hX_props i).2.2 hx0]
    · by_cases hy0 : ty i = 0
      · simp [p, hy0, (hY_props i).2.2 hy0]
      · dsimp only [p, α, β]
        simp only [hx0, hy0, ↓reduceIte]
        ext a b
        simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Complex.real_smul]
        have hxC : ((tx i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
        have hyC : ((ty i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
        push_cast
        field_simp [hxC, hyC]
  have hρ_eq : ρ = ∑ i, p i • (α i ⊗ₖ β i) := by
    rw [hsum]
    exact Finset.sum_congr rfl fun i _ => (hterm i).symm
  have hp_sum : ∑ i, p i = 1 := by
    have htr_eq := congrArg (fun M : Mat4 => M.trace.re) hρ_eq
    rw [hρ.2] at htr_eq
    simp only [Complex.one_re, Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker,
      (hα_dm _).2, (hβ_dm _).2, mul_one, Complex.real_smul, Complex.re_sum] at htr_eq
    simpa using htr_eq.symm
  exact ⟨r, p, α, β, fun i => mul_nonneg (hX_props i).1 (hY_props i).1, hp_sum, hα_dm, hβ_dm, hρ_eq⟩

theorem isSeparable_embedTwoQubit_of_isSeparable (k : ℕ) {ρ₄ : Mat4} (hsep : IsSeparableJ ρ₄) :
    IsSeparableJ (embedTwoQubitJ k ρ₄) := by
  obtain ⟨r, p, α, β, hp, hp_sum, hα, hβ, rfl⟩ := hsep
  refine ⟨r, p, α, fun i => embedQudit2 k (β i), hp, hp_sum, hα,
    fun i => isDensityMatrix_embedQudit2 k (hβ i), ?_⟩
  ext x y
  by_cases hx : x.2.val < 2 <;> by_cases hy : y.2.val < 2
  · simp only [embedTwoQubitJ, hx, hy, ↓reduceDIte, Matrix.sum_apply, Matrix.smul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [kronecker_embedQudit2]
    simp [embedTwoQubitJ, hx, hy]
  · simp only [embedTwoQubitJ, hx, hy, ↓reduceDIte, Matrix.sum_apply, Matrix.smul_apply]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [kronecker_embedQudit2]; simp [embedTwoQubitJ, hx, hy]
  · simp only [embedTwoQubitJ, hx, ↓reduceDIte, Matrix.sum_apply, Matrix.smul_apply]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [kronecker_embedQudit2]; simp [embedTwoQubitJ, hx]
  · simp only [embedTwoQubitJ, hx, ↓reduceDIte, Matrix.sum_apply, Matrix.smul_apply]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [kronecker_embedQudit2]; simp [embedTwoQubitJ, hx]

theorem isSeparable_embedTwoQubit_iff_isPPT_proof
    (k : ℕ) (ρ₄ : Mat4) (hρ₄ : IsDensityMatrixJ ρ₄) :
    IsSeparableJ (embedTwoQubitJ k ρ₄) ↔ IsPPTJ (embedTwoQubitJ k ρ₄) := by
  refine ⟨isPPT_of_isSeparableJ, fun hPPT_emb => ?_⟩
  have hPPT4 : IsPPTJ ρ₄ := by
    have hc : (compress4 k (partialTransposeJ (embedTwoQubitJ k ρ₄))).PosSemidef :=
      posSemidef_compress4 k hPPT_emb
    rw [compress4_partialTranspose, compress4_embedTwoQubit] at hc
    exact hc
  exact isSeparable_embedTwoQubit_of_isSeparable k (isSeparable_of_isPPT_two_qubitJ ρ₄ hρ₄ hPPT4)

end
end JohnstonProofs
