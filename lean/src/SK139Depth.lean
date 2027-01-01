import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Monotone.Basic

/-! Spectral 7.22, lines 11166–11181. These definitions record a proposition,
without assuming it or adding the elimination algorithm used in the proof. -/
namespace Erdos366.Skeleton.Depths
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K : Type} [Field K] {N : ℕ}

def row (K : Type) [Field K] (i : Fin N) : Fin N → K :=
  fun j => if i = j then 1 else 0

def first (v : Fin N → K) (i : Fin N) : Prop :=
  v i ≠ 0 ∧ ∀ j, j < i → v j = 0

/-- All possible *last* indices, not the first indices of the matched basis. -/
def pivots (V : Submodule K (Fin N → K)) : Finset (Fin N) :=
  Finset.univ.filter fun j => ∃ v ∈ V, v j ≠ 0 ∧ ∀ i, j < i → v i = 0

def forward (V : Submodule K (Fin N → K)) (H : ℝ) (h : Fin N → ℝ) (t : ℝ) :=
  Submodule.span K
    ({v : Fin N → K | v ∈ V ∧ t ≤ H} ∪ {v | ∃ j, v = row K j ∧ t ≤ h j})

def reverse (K : Type) [Field K] (H : ℝ) (h : Fin N → ℝ) (t : ℝ) :=
  Submodule.span K {v : Fin N → K | ∃ j, v = row K j ∧ t ≤ H - h j}

/-- Extension of the two weighted coordinate lists on one subspace. -/
def matched (V : Submodule K (Fin N → K)) : Prop :=
  ∀ (H : ℝ) (h : Fin N → ℝ), StrictAnti h → (∀ i, 0 < h i ∧ h i < H) →
    ∃ (v : Module.Basis (Fin N) K (Fin N → K)) (w : Fin N → ℝ),
      (∀ i, first (v i) i ∧ h i ≤ w i ∧ w i ≤ H ∧
        v i ∈ forward V H h (w i) ∧ v i ∈ reverse K H h (H - h i) ∧
        0 ≤ (w i - h i)/2 ∧ (w i - h i)/2 ≤ H/2) ∧
      (∑ i, (w i - h i)/2) = (∑ j ∈ pivots V, (H - h j))/2

/-- Literal statement for fields in Type 0. Indices in Fin N are zero-based. -/
def matchingDepths : Prop :=
  ∀ (K : Type) [Field K] (N : ℕ) (V : Submodule K (Fin N → K)), matched V

end
end Erdos366.Skeleton.Depths
