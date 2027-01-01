import SK225End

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


open OAI.NumberTheory.Beal.NeutralSubstitution Global366.SymStep
open Erdos366.Skeleton.ShortRows Erdos366.DMap Global366.GainLink.Packet
open OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
theorem rotated240 (r : Gal(E/ℚ)) {w : Place E → ℝ} {m : ℝ} (hw : HasMean w m) :
    HasMean (fun v => w (r • v)) m := by
  refine ⟨Place.hasFiniteSupport_comap (r.symm : E →+* E) hw.light, ?_⟩
  exact (Place.weighted_comap (r.symm : E →+* E) (f := w) hw.light).trans hw.eq

omit [IsGalois ℚ E] in
/-- The two indicators cannot both occur if the second direction
moves under an automorphism fixing the original point. -/
theorem disjoint240 {g r : Gal(E/ℚ)} (hy : y ≠ 0) (hr : r (x/y) = x/y)
    (hm : r (g (x/y)) ≠ g (x/y)) (v : FinPlace E)
    (hf : frob (r • v) = r * frob v * r⁻¹) :
    ¬ (g x * frob v y = g y * frob v x ∧
       g x * frob (r • v) y = g y * frob (r • v) x) := by
  have e (s : Gal(E/ℚ)) (hs : g x * s y = g y * s x) : g (x/y) = s (x/y) := by
    rw [map_div₀,map_div₀,div_eq_div_iff (map_ne_zero_iff _ g.injective |>.mpr hy)
      (map_ne_zero_iff _ s.injective |>.mpr hy),hs,mul_comm]
  rintro ⟨h,k⟩
  apply hm
  have h₁ := e _ h
  have h₂ := e _ k
  have hi : r⁻¹ (x/y) = x/y := by
    apply r.injective
    rw [hr]
    exact r.apply_symm_apply _
  rw [hf] at h₂
  change g (x/y) = r (frob v (r⁻¹ (x/y))) at h₂
  rw [hi] at h₂
  exact (congrArg r h₁).trans h₂.symm


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rotated240
#print axioms Erdos366.Skeleton.Neutral.disjoint240
