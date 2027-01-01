import SK202Scaled
import SK202Mass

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


open WindowPrice Erdos366.Skeleton.ShortRows
open OAI.NumberTheory.Beal.NeutralSubstitution
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
  {m : ℕ} (R : Sheets201 E S n m) {δ : ℝ} (hδ : 0 < δ)
  (k : Option S × Gal(E/ℚ) → Fin m → ℕ)

/-- Supply at the single resonant window. The coefficient K is
chosen before the number of bands. There is no cost in this premise
and no claim about an unattainable rate of simultaneous approximation. -/
def resonant202 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ r > (0:ℝ), ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < r →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, ∃ N : ℕ,
      ∀ (k : Option S × Gal(E/ℚ) → Fin m → ℕ) (R : Sheets201 E S n m),
      (∀ z i, N ≤ k z i) →
      (∀ h σ i, shortSheet201 d b h σ η (Real.exp δ) (k (h,σ) i) (R h σ i)) →
      ∀ v ∈ extra201 d b a k (Real.exp δ), ∀ j : index201 d a (m := m),
      (∃ q, ShortRows.resonant d.mesh
        ((Real.exp δ) ^ k (j.2.2.2.2.1,j.2.2.1) j.2.2.2.1) (Real.exp δ) v.resPrime q) →
      oneRead202 d b t U a l R hδ k v (damp202 K v.resPrime) j

theorem chooseCost202 {ε D C : ℝ} (hε : 0 < ε) (hD : 0 ≤ D) (hC : 0 ≤ C) :
    ∃ u : ℝ, 0 < u ∧ u ≤ ε ∧ D*(C*u) ≤ ε := by
  have h : 0 < D*C+1 := by positivity
  let u := ε/(D*C+1)
  have hu : 0 < u := div_pos hε h
  have he : (D*C+1)*u = ε := mul_div_cancel₀ _ h.ne'
  exact ⟨u,hu,div_le_self hε.le (le_add_of_nonneg_left (mul_nonneg hD hC)),
    by linarith only [he,hu]⟩

omit [IsGalois ℚ E] [Fintype S] in
theorem late202 {B : ℝ} (N : ℕ) (h : ∀ z i, max B (δ*N) ≤ δ*k z i)
    (hpos : 0 < δ) (z : Option S × Gal(E/ℚ)) (i : Fin m) :
    B ≤ δ*k z i ∧ N ≤ k z i := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (h z i)
  have h₃ := (mul_le_mul_iff_right₀ hpos).mp h₂
  exact ⟨h₁,by exact_mod_cast h₃⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.resonant202
#print axioms Erdos366.Skeleton.Neutral.chooseCost202
#print axioms Erdos366.Skeleton.Neutral.late202
