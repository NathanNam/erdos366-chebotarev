import SK248End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (i : S) (σ : Gal(E/ℚ))

/-- A nonnegative integral order table on the mesh. The argument is
the actual local automorphism, before the change of labels. -/
def quota249 (D : Mesh) (q : Gal(E/ℚ) → ℕ → ℕ) (s ρ : ℝ) (v : FinPlace E) : ℕ :=
  constQ200 D (q (frob v)) s ρ v.resPrime

def target249 (D : Mesh) (q : Gal(E/ℚ) → ℕ → ℕ) : ℝ :=
  (∑ φ : Gal(E/ℚ), ∑ m ∈ Finset.range D.N, (q φ m : ℝ) *
    (1/D.z m - 1/D.z (m+1))) / (Module.finrank ℚ E : ℝ)

def off249 (x y : E) (D : Mesh) (g φ : Gal(E/ℚ)) (m : ℕ) : ℕ :=
  if g x * φ y = g y * φ x then 0 else order221 D m

def port249 (i : S) (σ φ : Gal(E/ℚ)) (m : ℕ) : ℕ :=
  d.scalar i (φ⁻¹ * σ) ((D.z m + D.z (m+1))/2)

/-- A single element, with the elementary absolute-value bounds.
This definition has no flag, symmetric row, basis, or comparison test. -/
def element249 (D : Mesh) (q : Gal(E/ℚ) → ℕ → ℕ) (η ρ : ℝ) (j : ℕ) : Prop :=
  ∃ z : E, z ≠ 0 ∧
    (∀ v : FinPlace E, v.abv z ≤ (v.resPrime.val:ℝ) ^ quota249 D q (ρ^j) ρ v) ∧
    ∀ τ : E →ₐ[ℚ] ℂ, ‖τ z‖ ≤ Real.exp (ρ^j * (-target249 D q + η))

def recurs249 (D : Mesh) (q : Gal(E/ℚ) → ℕ → ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∃ gap : ℕ,
    ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap), 0 < t ∧ element249 D q η (Real.exp δ) t


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.quota249
#print axioms Erdos366.Skeleton.Neutral.target249
#print axioms Erdos366.Skeleton.Neutral.off249
#print axioms Erdos366.Skeleton.Neutral.port249
#print axioms Erdos366.Skeleton.Neutral.element249
#print axioms Erdos366.Skeleton.Neutral.recurs249
