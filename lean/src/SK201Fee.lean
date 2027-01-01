import SK201Sheet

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

omit [IsGalois ℚ E] in
/-- For fixed m the choice of the lower band cutoff can be made
before selecting any of the actual bases, with no dependence on k. -/
theorem fee201 (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (k : Option S × Gal(E/ℚ) → Fin m → ℕ),
      (∀ z i, B ≤ δ*k z i) → ∀ R : Sheets201 E S n m,
      (∑ j : index201 d a (m := m),
        a.κ₀ * (rowWin201 d a R j).cut.I.mass * Real.log 5 / (band201 d a hδ k j).lo) ≤ ε := by
  let C := |a.κ₀ * (Cut.full a.out).I.mass * Real.log 5|
  let N := (Fintype.card (index201 d a (m := m)) : ℝ)
  have ht := (tendsto_const_nhds (x := N * C)).div_atTop
    (Real.tendsto_exp_atTop.const_mul_atTop a.pos)
  obtain ⟨B,hB⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨B,fun K hK A => ?_⟩
  refine (Finset.sum_le_sum (g := fun _ => C / (a.κ₀ * Real.exp B)) ?_).trans ?_
  · intro j _
    have hlo : a.κ₀ * Real.exp B ≤ (band201 d a hδ K j).lo :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (hK (j.2.2.2.2.1,j.2.2.1) j.2.2.2.1)) a.pos.le
    have hnum : a.κ₀ * (rowWin201 d a A j).cut.I.mass * Real.log 5 ≤ C :=
      le_abs_self _
    exact (div_le_div_of_nonneg_right hnum (band201 d a hδ K j).pos.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos a.pos (Real.exp_pos B)) hlo)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc]
  exact hB.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fee201
