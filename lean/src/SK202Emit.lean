import SK201InverseForward
import SK201Sheet
import OAI.NumberTheory.Beal.NeutralSubstitution.RowRealization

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


open WindowPrice Profile Spectral NeutralSubstitution
omit [IsGalois ℚ E] in
/-- A tap on each coordinate supplies the cleared row on any band
through any lower top at scale zero. At a positive scale integrality
of each coefficient suffices. -/
theorem emit202 {I : Type} [Fintype I] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {W : World Z.series} {c : Cut} (D : Band)
    {u t : ℝ} (ht : t ≤ u) (Q : Sheet201 E I) (i : I)
    (σ : Gal(E/ℚ)) (X : I → W.Val (fun _ => 𝓞 E))
    (hx : ∀ l, W.HasTapMod c u 0 (X l))
    (hc : κ = 0 ∨ ∀ l, v.abv (Q.χ i l) ≤ 1) :
    Z.RealizesProfile W c (D.lid 0 t (κ * -Real.log (v.abv (Q.den i : E))))
      (fun j ω => ∑ l, Q.num i l * (σ • X l j ω)) := by
  refine forward201 (D := D) (t := t) (Q.den i) _ (fun l => σ • X l) (Q.χ i)
    (fun _ => D.up 0 u) (fun _ => D.window_up ..)
    (fun l => ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ (hx l)) _) ?_ ?_
  · intro j ω
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    exact (congrArg (· * ((σ • X l j ω : 𝓞 E) : E)) (Q.eqn i l)).trans (mul_assoc _ _ _)
  intro l _ r hr
  rw [D.up_of_mem _ _ hr]
  have hlog : κ * Real.log (v.abv (Q.χ i l)) ≤ 0 := by
    rcases hc with h | h
    · simp [h]
    exact mul_nonpos_of_nonneg_of_nonpos Z.nonneg (Real.log_nonpos (v.abv.nonneg _) (h l))
  exact (add_le_of_nonpos_right hlog).trans
    (mul_le_mul_of_nonneg_right (ht.trans (le_max_right ..)) (D.pos.le.trans hr.1))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.emit202
