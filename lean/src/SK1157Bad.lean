import SK1157Rows
import SK1157Bands
import SK1157Total
import SK177Places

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


open Real Finset WindowPrice
set_option maxHeartbeats 12000000
set_option maxRecDepth 85000
variable (p : Plan d G) (l : L) (g : Gal(E/ℚ))

def pair1157 (A B : Band) : Plan d G :=
  {p with current := fun _ => {(l,g,A), (l,g,B)}, old := fun _ => ∅}

theorem negative1157 (i₀ : ↥d.positiveMass) :
    ∃ A B : Band, B.hi < A.lo ∧
      let p' := pair1157 d p l g A B
      normalizer (Calibration.first d p') * archFee d p' < 0 := by
  let x₁ := widen1157 G
  let t := 2*x₁
  let r := 2*x₁^2
  have hx : 1 < x₁ := wider1157 G
  have ht : 2 < t := by unfold t; linarith
  have ht' : 1 < t := by linarith
  have hr : t < r := by unfold t r; nlinarith
  have hr' : r < t*r := lt_mul_of_one_lt_left (by linarith) ht'
  let base : Plan d G := {p with old := fun _ => ∅}
  have hh : ∀ᶠ s : ℝ in atTop, ∀ a i,
      two1157 (s*1) (s*r) (s*t) (s*(t*r)) (log1157 d base a i l) < 0 :=
    eventually_all.mpr fun a => eventually_all.mpr fun i =>
      overlap1157 one_pos ht' hr hr' _
  obtain ⟨s,hs,h⟩ := ((eventually_gt_atTop (0:ℝ)).and hh).exists
  have hst : 0 < s*t := mul_pos hs (by linarith)
  let A := narrow1157 d G l s hs
  let B := narrow1157 d G l (s*t) hst
  have hba : B.hi < A.lo := nominal1157 d G l s hs t ht hst
  have hne : A ≠ B := fun he => (B.lt.trans hba).ne (congrArg Band.lo he.symm)
  refine ⟨A,B,hba,?_⟩
  intro p'
  have hrow (a : Fin p'.A) (i : ↥d.positiveMass) :
      (∑ k, currentCharge d p' a i k) < 0 := by
    rw [rowSum1157 d p' l g A B i a rfl, row1157 d p' l g A B hne i a rfl]
    rw [reciprocal1157 d p' l g s hs,reciprocal1157 d p' l g (s*t) hst]
    refine mul_neg_of_pos_of_neg (mul_pos (p'.tag l).mass_pos (batch_pos G)) ?_
    have he := h a i
    rw [mul_one,← mul_assoc s t r] at he
    exact he
  have h₀ : ∀ a, p'.old a = ∅ := fun _ => rfl
  rw [archFee,mul_div_cancel₀ _ (norm177 d p').ne']
  simp only [h₀,sum_empty,sum_const_zero,zero_add]
  have : Nonempty (Fin p'.A) := ⟨⟨0,p'.many⟩⟩
  have : Nonempty ↥d.positiveMass := ⟨i₀⟩
  exact sum_neg (fun a _ => sum_neg (fun i _ => hrow a i) univ_nonempty) univ_nonempty

theorem required1157 {sys : WindowPrice.System E} (hp : groupedAt175 d p sys) :
    0 ≤ normalizer (Calibration.first d p) * archFee d p := by
  have hb : (0 : Test E (Calibration.first d p).env).Taps := Test.all_zero _
  simpa only [sum_empty] using markerOnly175 d p sys hp 0 hb ∅

theorem obstruction1157 (i₀ : ↥d.positiveMass) :
    ∃ A B : Band, B.hi < A.lo ∧ ∀ (sys : WindowPrice.System E),
      ¬ groupedAt175 d (pair1157 d p l g A B) sys ∧
      ∀ P₀, ¬ totalCost1157 d P₀ (pair1157 d p l g A B) sys := by
  obtain ⟨A,B,hba,hneg⟩ := negative1157 d p l g i₀
  refine ⟨A,B,hba,fun sys => ?_⟩
  have h : ¬groupedAt175 d (pair1157 d p l g A B) sys :=
    fun ht => hneg.not_ge (required1157 d _ ht)
  exact ⟨h,fun P₀ hc => h (grouped1157 d P₀ _ sys hc)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pair1157
#print axioms Erdos366.Skeleton.Neutral.negative1157
#print axioms Erdos366.Skeleton.Neutral.required1157
#print axioms Erdos366.Skeleton.Neutral.obstruction1157
