import SK202Shift
import SK201Value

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

/-- The shift is the exact maximum that occurs in tiles177, including
the choice of endpoint when the height is negative. -/
def shift202 (η A : ℝ) (j : index201 d a (m := m)) : ℝ :=
  let V := price201 d a k (Real.exp δ) η A j
  let I := band201 d a hδ k j
  top201 d t a j + max (a.κ₀ * V / I.lo) (a.κ₀ * V / I.hi)

omit [IsGalois ℚ E] in
theorem bound202 {η : ℝ} (hη : 0 < η) (A : ℝ)
    (hw : ∀ h : Option S, -delta d h / Real.exp δ < -delta d h + η) :
    ∃ B : ℝ, ∀ (m : ℕ) (K : Option S × Gal(E/ℚ) → Fin m → ℕ),
      (∀ z i, B ≤ δ*K z i) → ∀ j : index201 d a (m := m),
        shift202 d t a hδ K η A j ≤
          a.floor j.1 + (t j.2.2.2.2.1 - delta d j.2.2.2.2.1 + 3*η) := by
  obtain ⟨B,hB⟩ := far202 (S := S) (n := n) hη A
  refine ⟨B,fun m K hK j => ?_⟩
  obtain ⟨α,b',σ,i,h,u⟩ := j
  let s := Real.exp (δ*K (h,σ) i)
  have he : Real.exp δ ^ K (h,σ) i = s := by
    rw [← Real.exp_nat_mul,mul_comm]
  have hc := endpoints202 a.pos (Real.one_lt_exp_iff.mpr hδ) (Real.exp_pos _)
    hη (hw h) (hB h _ (hK (h,σ) i))
  simp only [shift202,price201,band201,top201,Band.lo_scale,Band.hi_scale,
    logBand_lo,logBand_hi,he,add_assoc]
  change a.floor α + (t h + max _ _) ≤ _
  rw [sub_eq_add_neg,add_assoc]
  exact add_le_add_right (add_le_add_right hc _) _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shift202
#print axioms Erdos366.Skeleton.Neutral.bound202
