import SK148Range
import SK148Project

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



variable (b : Stage d)

/-- For one ready plan, adding a buffer of z to the scaled demand
still fits below the marker ceiling, the cap and all earlier blocks. -/
theorem heightBounds211 {D U : ℝ} {t : Option S → ℝ} {a : Plan d G}
    (hD : 1 ≤ D) (ht : gaps d b D t) (hU : ∀ h, t h + 1 ≤ U)
    (hr : ready d U a) (hf : ∀ α, 0 ≤ a.floor α)
    (α : Fin a.A) (h : Option S) (z : ℝ) (hz : 0 ≤ z) :
    let a0 := z*(a.floor α + t h)
    let H := a0 + z
    0 ≤ a0 ∧ H ≤ z*(G:ℝ)^300/jetLoss d ∧ H ≤ z*(a.floor α + U) ∧
      ∀ k, d.form.priority k < d.form.priority h → H ≤ z*(a.floor α + t k) := by
  intro a0 H
  have ht0 : 0 ≤ t h := by
    simpa only [sub_zero] using (ht h 0 (Or.inl rfl)).2.1.le
  have liftH (u : ℝ) (hu : t h + 1 ≤ u) : H ≤ z*(a.floor α + u) := by
    have hle : a.floor α + t h + 1 ≤ a.floor α + u :=
      (add_assoc _ _ _).le.trans (add_le_add_right hu _)
    simpa only [H,a0,mul_add,mul_one] using mul_le_mul_of_nonneg_left hle hz
  have hcap := liftH U (hU h)
  refine ⟨mul_nonneg hz (add_nonneg (hf α) ht0),?_,hcap,?_⟩
  · rw [mul_div_assoc]
    exact hcap.trans (mul_le_mul_of_nonneg_left ((hr.2.1 α).trans hr.1).le hz)
  · intro k hkh
    have hk := (ht k (t h) (Or.inr ⟨h,hkh,rfl⟩)).1
    exact liftH _ (by linarith only [hk,hD])

/-- Select cutoffs in the order of supply202. The finite simultaneous
bound on U remains valid when the old place set is empty, in which case
the quantified part of the original high condition is vacuous. -/
theorem heights211 :
    ∀ᶠ D : ℝ in atTop, ∀ t : Option S → ℝ, gaps d b D t →
    ∀ᶠ U : ℝ in atTop, high d b t U →
    ∀ (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G), calibrated d b U sys q →
    ∀ᶠ G : ℕ in atTop, ready d U (q G) →
      markerClause d (q G) ∧ 0 < (q G).κ₀ ∧
      ∀ (α : Fin (q G).A) (h : Option S) (z : ℝ), 0 ≤ z →
        let a0 := z*((q G).floor α + t h)
        let H := a0 + z
        0 ≤ a0 ∧ H ≤ z*(G:ℝ)^300/jetLoss d ∧ H ≤ z*((q G).floor α + U) ∧
          ∀ k, d.form.priority k < d.form.priority h → H ≤ z*((q G).floor α + t k) := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with D hD
  intro t ht
  have hu : ∀ᶠ U : ℝ in atTop, ∀ h, t h + 1 ≤ U :=
    eventually_all.mpr fun h => eventually_ge_atTop _
  filter_upwards [hu] with U hU
  intro _ sys q hc
  filter_upwards [floors d q hc.2.1.1, hc.2.1.2.2] with G hf hm
  intro hr
  exact ⟨hm, (q G).pos, heightBounds211 d b hD ht hU hr hf⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.heightBounds211
#print axioms Erdos366.Skeleton.Neutral.heights211
