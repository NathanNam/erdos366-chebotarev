import SK184Cold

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


open WindowPrice Profile Spectral

omit [IsGalois ℚ E] in
/-- The finite family can be a list of coordinates or already
transformed signals. The valuation of the clearing denominator is
paid once, independently of the number of nonzero terms. -/
theorem forward201 {I : Type} [Fintype I] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {W : World Z.series} {c : Cut} {D : Band} {t : ℝ}
    (den : 𝓞 E) (Y : W.Val (fun _ => 𝓞 E)) (X : I → W.Val (fun _ => 𝓞 E))
    (a : I → E) (f : I → ℝ → ℝ)
    (hf : ∀ i, Window 0 (f i)) (hx : ∀ i, Z.RealizesProfile W c (f i) (X i))
    (hy : ∀ j ω, (Y j ω : E) = (den : E) * ∑ i, a i * (X i j ω : E))
    (hle : ∀ i, a i ≠ 0 → ∀ r ∈ D, t * r + κ * Real.log (v.abv (a i)) ≤ f i r * r) :
    Z.RealizesProfile W c (D.lid 0 t (κ * -Real.log (v.abv (den : E)))) Y := by
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ
    (fun i => (den : E) * a i) (fun i _ => hx i) ?_
    (fun i _ => (hf i).toRadial) (D.window_lid ..).toRadial ?_
  · intro j ω
    rw [hy, Finset.mul_sum]
    simp only [mul_assoc]
  intro i _ hai r hr h
  obtain ⟨hd,ha⟩ := mul_ne_zero_iff.mp hai
  by_cases hD : r ∈ D
  · rw [D.lid_of_mem _ _ _ hD] at h ⊢
    rw [max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le,
      map_mul, Real.log_mul (v.abv.pos hd).ne' (v.abv.pos ha).ne']
    field_simp
    linarith only [hle i ha r hD]
  rw [D.lid_of_notMem _ _ _ hD] at h
  exact False.elim (lt_irrefl _ h)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.forward201
