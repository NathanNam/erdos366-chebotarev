import SK264End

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


open Finset
open scoped BigOperators

theorem budget265 {H W W' R R' e : ℝ} (hG : 0 < G) (hH : 0 < H)
    (hw : W ≤ W') (hr : R ≤ R') :
    budget203 G H W R e ≤ budget203 G H W' R' e := by
  have hl : 0 ≤ Real.log G := Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt hG)
  have hb : 0 ≤ radius203 G H := by unfold radius203; positivity
  have ht : 0 ≤ error203 G H := by unfold error203; positivity
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hr hb))
    (mul_le_mul_of_nonneg_right (add_le_add hw hr) ht)

/-- Converting at most G reserve letters to a common width interval. -/
theorem width265 {I : Type} [Fintype I] (hi : Fintype.card I ≤ G)
    {W D : ℝ} (hD : 0 ≤ D) (hd : D ≤ (G:ℝ)^4)
    (z : I → Prop) [DecidablePred z] :
    let w := W + ∑ i, if z i then -D else 0
    W-(G:ℝ)^5 ≤ w ∧ w ≤ W+(G:ℝ)^4 := by
  intro w
  have hu : (∑ i, if z i then -D else 0) ≤ 0 :=
    sum_nonpos fun i _ => by split <;> linarith only [hD]
  have hl : (∑ _ : I, -((G:ℝ)^4)) ≤ ∑ i, if z i then -D else 0 :=
    sum_le_sum fun i _ => by split <;> linarith only [hd,hD]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_neg] at hl
  have hc := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (Fintype.card I:ℝ) ≤ G)
    (show 0 ≤ (G:ℝ)^4 by positivity)
  unfold w
  constructor <;> linarith only [hl,hu,hc,hD,hd]

theorem scale265 {g D W J : ℝ} (hg : 1 ≤ g)
    (hD : D ≤ g^4) (hW : W ≤ 2*g^100) :
    W+g^4 ≤ 3*g^100 ∧
    W+g^4-(W-g^5)+D+(J+1)*g^5+7 ≤ (J+11)*g^5 := by
  constructor
  · linarith only [hW,pow_le_pow_right₀ hg (show 4 ≤ 100 by decide)]
  · linarith only [hD,pow_le_pow_right₀ hg (show 4 ≤ 5 by decide),one_le_pow₀ hg (n:=5)]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.budget265
#print axioms Erdos366.Skeleton.Neutral.width265
#print axioms Erdos366.Skeleton.Neutral.scale265
