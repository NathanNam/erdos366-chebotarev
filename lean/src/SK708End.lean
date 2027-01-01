import SK707End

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


open Matrix
variable {L D : Type} [Field L] [DecidableEq D] [Fintype D]
    (v : AbsoluteValue L ℝ) {b c g : ℝ} (hb : 0 < b) (hu : IsNonarchimedean v)
    (hc : 0 ≤ c) (hg : 2*c < g)
    (l : D → ℝ) (hi : Function.Injective l)
set_option maxHeartbeats 9500000
set_option maxRecDepth 18000
local notation "r₀" => Real.exp (-((g-c)/b))

include hb hu hc hg hi in
theorem sweep708 {m : ℕ} (w : Fin m → D → ℝ) (M : Fin m → Matrix D D L)
    (hw : ∀ j i k, l i < l k → w j i + g ≤ w j k)
    (hm : ∀ j, scores700 v b c (w j) (M j)) :
    ∃ (A B : Matrix D D L) (q : Fin m → D → L),
      pair703 v r₀ (-l) A B ∧ (∀ j i, v (q j i) = Real.exp (-(w j i/b))) ∧
      ∀ U V : Matrix D D L, pair703 v r₀ l U V →
        ∃ W : Fin (m+1) → Matrix D D L,
          W 0 = U * B ∧ (∀ j, small701 v r₀ (W j - 1)) ∧
          ∀ j : Fin m, W j.castSucc * M j = diagonal (q j) * W j.succ := by
  have hr : 0 ≤ r₀ := (Real.exp_pos _).le
  have hr' : r₀ ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (div_nonneg (by linarith only [hc,hg]) hb.le))
  induction m with
  | zero =>
    refine ⟨1,1,Fin.elim0,base703 v hr (-l),fun j => j.elim0,?_⟩
    intro U V hU
    exact ⟨fun _ => U,(mul_one _).symm,fun _ => hU.pos.1,fun j => j.elim0⟩
  | succ m ih =>
    obtain ⟨A',B',q',hA',hq',ht⟩ := ih (fun j => w j.succ) (fun j => M j.succ)
      (fun j => hw j.succ) (fun j => hm j.succ)
    obtain ⟨A,B,q,hA,hq,hs⟩ :=
      step707 v hb hu hc hg l (w 0) hi (hw 0) (hm 0) hA'
    refine ⟨A,B,Fin.cons q q',hA,?_,?_⟩
    · intro j i
      cases j using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hq i
      | succ j => simpa only [Fin.cons_succ] using hq' j i
    intro U V hU
    obtain ⟨U',V',hU',he⟩ := hs U V hU
    obtain ⟨W,h₀,hW,hM⟩ := ht U' V' hU'
    refine ⟨Fin.cons (U * B) W,Fin.cons_zero _ _,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact nearMul701 v hr hr' hu hU.pos.1 hA.neg.1
      | succ j => rw [Fin.cons_succ]; exact hW j
    intro j
    cases j using Fin.cases with
    | zero =>
      rw [show (0 : Fin (m+1)).castSucc = (0 : Fin (m+2)) from rfl,Fin.cons_zero,Fin.cons_zero,Fin.cons_succ,h₀,he]
    | succ j =>
      rw [show j.succ.castSucc = j.castSucc.succ from rfl,Fin.cons_succ,Fin.cons_succ,Fin.cons_succ]
      exact hM j

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sweep708
