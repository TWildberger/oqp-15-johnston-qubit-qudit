/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Open Quantum Problem 15: Johnston $2 \times (k + 2)$ Qubit-Qudit Spectral Necessity & Block-Embedding (`Challenge.lean`)

Preserves all six upstream `FormalConjectures/OpenQuantumProblems/15.lean` definitions
(`IsDensityMatrix`, `partialTranspose`, `IsPPT`, `IsSeparable`, `IsAbsolutelySeparable`,
`IsAbsolutelyPPT`) verbatim and formalizes Nathaniel Johnston's general $2 \times (k + 2)$
qubit-qudit spectral necessity inequality $\lambda_1 \le \lambda_{2k+3} + 2\sqrt{\lambda_{2k+2}
\lambda_{2k+4}}$ ([Jo13, Theorem 1], for arbitrary $k : \mathbb{N}$) together with the exact
$2 \times (k + 2)$ two-qubit block-embedding Peres–Horodecki separability equivalence.

## References
- Open Quantum Problems, Problem 15: <https://oqp.iqoqi.oeaw.ac.at/separability-from-spectrum>
- Formal Conjectures issue #3421: <https://github.com/google-deepmind/formal-conjectures/issues/3421>
- [Jo13] N. Johnston, *Separability from spectrum for qubit-qudit states*,
  Phys. Rev. A 88, 062330 (2013).
- [VADD01] F. Verstraete, K. Audenaert, T. De Bie and B. De Moor,
  *Maximally entangled mixed states of two qubits*, Phys. Rev. A 64, 012316 (2001).
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem15

variable {n m : Type*} [Fintype n] [Fintype m]

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial transpose $\rho^\Gamma$ on the second factor, defined by
$(X \otimes Y)^\Gamma = X \otimes Y^\intercal$ on simple tensors and extended linearly. -/
def partialTranspose (ρ : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun i j => ρ (i.1, j.2) (j.1, i.2)

/-- A state has a positive partial transpose (is PPT) if $\rho^\Gamma \succeq 0$. -/
def IsPPT (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  (partialTranspose ρ).PosSemidef

/-- A state on $\mathbb{C}^n \otimes \mathbb{C}^m$ is separable if it is a convex combination
$\sum_i p_i\, \alpha_i \otimes \beta_i$ of products of density matrices. By Carathéodory's theorem,
finite sums suffice. -/
def IsSeparable (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (α : Fin r → Matrix n n ℂ) (β : Fin r → Matrix m m ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsDensityMatrix (α i)) ∧
      (∀ i, IsDensityMatrix (β i)) ∧ ρ = ∑ i, p i • (α i ⊗ₖ β i)

variable [DecidableEq n] [DecidableEq m]

/-- A state $\rho$ is absolutely separable (separable from spectrum) if $U \rho U^\dagger$ is
separable for every unitary $U$. -/
def IsAbsolutelySeparable (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (n × m) ℂ, IsSeparable (U * ρ * star U)

/-- A state $\rho$ is absolutely PPT (PPT from spectrum) if $U \rho U^\dagger$ is PPT for every
unitary $U$. -/
def IsAbsolutelyPPT (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (n × m) ℂ, IsPPT (U * ρ * star U)

/-- Canonical zero-padded block embedding of a two-qubit operator on $\mathbb{C}^2 \otimes \mathbb{C}^2$
into the leading $\mathrm{Fin}\;2 \times \{0, 1\}$ subspace of $\mathbb{C}^2 \otimes \mathbb{C}^{k+2}$. -/
def embedTwoQubit (k : ℕ) (ρ₄ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin (k + 2)) (Fin 2 × Fin (k + 2)) ℂ :=
  fun i j =>
    if hi : i.2.val < 2 then
      if hj : j.2.val < 2 then
        ρ₄ (i.1, ⟨i.2.val, hi⟩) (j.1, ⟨j.2.val, hj⟩)
      else 0
    else 0

/-- Every absolutely separable state on $\mathbb{C}^n \otimes \mathbb{C}^m$ is absolutely PPT. -/
theorem isAbsolutelyPPT_of_isAbsolutelySeparable
    (ρ : Matrix (n × m) (n × m) ℂ) (h : IsAbsolutelySeparable ρ) :
    IsAbsolutelyPPT ρ := by
  sorry

/-- **Johnston [Jo13, Theorem 1] ($2 \times (k + 2)$ Qubit-Qudit Spectral Necessity):**
For every $k : \mathbb{N}$ and any state $\rho$ on $\mathbb{C}^2 \otimes \mathbb{C}^{k+2}$
unitarily congruent to any nonnegative diagonal $d$ whose four leading $\mathrm{Fin}\;2 \times \{0, 1\}$
entries satisfy $0 \le d\,(1, 1) \le d\,(1, 0) \le d\,(0, 1) \le d\,(0, 0)$, if $\rho$ is absolutely PPT
then $d\,(0, 0) \le d\,(1, 0) + 2\sqrt{d\,(0, 1)\, d\,(1, 1)}$ (recovering Johnston's [Jo13, Theorem 1]
extremal-eigenvalue bound upon permuting $(\lambda_1, \lambda_{2k+2}, \lambda_{2k+3}, \lambda_{2k+4})$ onto $\mathrm{Fin}\;2 \times \{0, 1\}$). -/
theorem separability_from_spectrum.variants.johnston_qubit_qudit_spectral_necessity
    (k : ℕ)
    (ρ : Matrix (Fin 2 × Fin (k + 2)) (Fin 2 × Fin (k + 2)) ℂ)
    (d : Fin 2 × Fin (k + 2) → ℝ)
    (hd_min : 0 ≤ d (1, 1))
    (hd_34 : d (1, 1) ≤ d (1, 0))
    (hd_23 : d (1, 0) ≤ d (0, 1))
    (hd_12 : d (0, 1) ≤ d (0, 0))
    (hspec : ∃ V ∈ Matrix.unitaryGroup (Fin 2 × Fin (k + 2)) ℂ,
      ρ = V * Matrix.diagonal (fun p => ((d p : ℝ) : ℂ)) * star V)
    (h : IsAbsolutelyPPT ρ) :
    d (0, 0) ≤ d (1, 0) + 2 * Real.sqrt (d (0, 1) * d (1, 1)) := by
  sorry

/-- **Johnston [Jo13, Theorem 1] (Absolute-Separability Spectral Necessity on $\mathbb{C}^2 \otimes \mathbb{C}^{k+2}$):**
For any state $\rho$ on $\mathbb{C}^2 \otimes \mathbb{C}^{k+2}$ unitarily congruent to any nonnegative diagonal $d$ whose four leading $\mathrm{Fin}\;2 \times \{0, 1\}$ entries satisfy $0 \le d\,(1, 1) \le d\,(1, 0) \le d\,(0, 1) \le d\,(0, 0)$,
`IsAbsolutelySeparable ρ` implies $d\,(0, 0) \le d\,(1, 0) + 2\sqrt{d\,(0, 1)\, d\,(1, 1)}$ (recovering Johnston's [Jo13, Theorem 1] extremal-eigenvalue bound upon permuting $(\lambda_1, \lambda_{2k+2}, \lambda_{2k+3}, \lambda_{2k+4})$ onto $\mathrm{Fin}\;2 \times \{0, 1\}$). -/
theorem separability_from_spectrum.variants.johnston_qubit_qudit_abs_sep_spectral_necessity
    (k : ℕ)
    (ρ : Matrix (Fin 2 × Fin (k + 2)) (Fin 2 × Fin (k + 2)) ℂ)
    (d : Fin 2 × Fin (k + 2) → ℝ)
    (hd_min : 0 ≤ d (1, 1))
    (hd_34 : d (1, 1) ≤ d (1, 0))
    (hd_23 : d (1, 0) ≤ d (0, 1))
    (hd_12 : d (0, 1) ≤ d (0, 0))
    (hspec : ∃ V ∈ Matrix.unitaryGroup (Fin 2 × Fin (k + 2)) ℂ,
      ρ = V * Matrix.diagonal (fun p => ((d p : ℝ) : ℂ)) * star V)
    (h : IsAbsolutelySeparable ρ) :
    d (0, 0) ≤ d (1, 0) + 2 * Real.sqrt (d (0, 1) * d (1, 1)) := by
  sorry

/-- **Exact $2 \times (k + 2)$ Block-Embedding Peres–Horodecki Equivalence:**
For every $k : \mathbb{N}$ and every two-qubit density matrix $\rho_4$, its canonical block
embedding `embedTwoQubit k ρ₄` into $\mathbb{C}^2 \otimes \mathbb{C}^{k+2}$ is separable if and only
if it has a positive partial transpose. -/
theorem isSeparable_embedTwoQubit_iff_isPPT
    (k : ℕ)
    (ρ₄ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hρ₄ : IsDensityMatrix ρ₄) :
    IsSeparable (embedTwoQubit k ρ₄) ↔ IsPPT (embedTwoQubit k ρ₄) := by
  sorry

end OpenQuantumProblem15
