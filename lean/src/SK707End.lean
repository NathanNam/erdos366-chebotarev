import SK704End
import SK705End
import SK706End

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


open Matrix Finset
variable {L D : Type} [Field L] [DecidableEq D] [Fintype D]
    (v : AbsoluteValue L ℝ) {b c g : ℝ} (hb : 0 < b) (hu : IsNonarchimedean v)
    (hc : 0 ≤ c) (hg : 2*c < g)
    (l w : D → ℝ) (hi : Function.Injective l)
    (hw : ∀ i k, l i < l k → w i + g ≤ w k)
set_option maxHeartbeats 6200000
set_option maxRecDepth 15000
local notation "r₀" => Real.exp (-((g-c)/b))

include hb hu hc hg hi hw in
theorem step707 {M A' B' : Matrix D D L} (hm : scores700 v b c w M)
    (hA : pair703 v r₀ (-l) A' B') :
    ∃ (A B : Matrix D D L) (q : D → L),
      pair703 v r₀ (-l) A B ∧ (∀ i, v (q i) = Real.exp (-(w i/b))) ∧
      ∀ U V : Matrix D D L, pair703 v r₀ l U V →
        ∃ U' V' : Matrix D D L, pair703 v r₀ l U' V' ∧
          U * B * M = diagonal q * (U' * B') := by
  have hw' (i k : D) (h : l i < l k) : w i ≤ w k :=
    (le_add_of_nonneg_right (by linarith only [hc,hg] : 0 ≤ g)).trans (hw i k h)
  have hv := right705 v hb hu hc hg l w hw' hm hA.pos
  obtain ⟨A,B,F,G,q,hP,hQ,hq,he⟩ := ldu704 v hb hu hc hg l w hi hw _ hv
  refine ⟨A,B,q,hP,hq,?_⟩
  intro U V hU
  have hne (i : D) : q i ≠ 0 := by
    intro h
    have ha := hq i
    rw [h,map_zero] at ha
    exact (Real.exp_pos _).ne ha
  have heq (i j : D) (h : l i < l j) : v (q j) ≤ v (q i) := by
    rw [hq,hq,Real.exp_le_exp,neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (hw' i j h) hb.le
  have hx := pair706 v l q hne heq hU
  have hr : 0 ≤ r₀ := (Real.exp_pos _).le
  have hr' : r₀ ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (div_nonneg (by linarith only [hc,hg]) hb.le))
  refine ⟨_,_,mul703 v hr hr' l hu hx hQ,?_⟩
  calc
    U * B * M = U * (B * (M*A')) * B' := by simp only [mul_assoc,hA.mul,mul_one]
    _ = (U * diagonal q) * F * B' := by rw [he,mul_assoc A,← mul_assoc B,hP.rev,one_mul,← mul_assoc U]
    _ = _ := by rw [slide706 q hne]; simp only [mul_assoc]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.step707
