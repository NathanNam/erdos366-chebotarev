import LevelClipRows

/-! Distinct classes. Compare the before and after reverse products,
and account for each auxiliary line by its old minus new order
times the order at the other class. -/
namespace Global366.LevelClip
open Finset SlotEnergy.Component SlotEnergy.Component.Interlace
open SlotEnergy.Component.Splice.Cross.Tail.Sink
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

def reversePart (p q : Spec) (n h x : ℕ) (hx : x ≤ n/2) : ℝ :=
  (p.clip n h h (upIndex n x hx):ℝ) * q.clip n h h (downIndex n x)

def auxiliary (p q : Spec) (n L H x : ℕ) (hx : x ≤ n/2) : ℝ :=
  ((p.clip n L L (upIndex n x hx):ℝ) - p.clip n L H (upIndex n x hx)) * q.bottom n L +
  ((p.clip n L H (downIndex n x):ℝ) - p.clip n H H (downIndex n x)) * q.ceiling n H

def pairAt (p q : Spec) (n L H x : ℕ) (hx : x ≤ n/2) : ℝ :=
  reversePart p q n H x hx + reversePart q p n H x hx -
  (reversePart p q n L x hx + reversePart q p n L x hx) +
  auxiliary p q n L H x hx + auxiliary q p n L H x hx

def pairRound (p q : Spec) (n L H : ℕ) :=
  ∑ i : Fin (n/2), pairAt p q n L H (i.val+1) i.isLt

variable {p q : Spec} {n L H x J : ℕ} (he : Even n) (hp : p.b = p.a) (hq : q.b = q.a)
include he hp hq

theorem pairAt_eq (le : L ≤ H) (h : H ≤ n/2) (hx : x ≤ n/2) :
    pairAt p q n L H x hx = increment p.a q.a L H x := by
  unfold pairAt reversePart auxiliary
  simp only [clip_upper p he hp hx,clip_lower p he hp hx,
             clip_upper q he hq hx,clip_lower q he hq hx,
             (clip_guard p (le.trans h) hp).1,(clip_guard q (le.trans h) hq).1,
             (clip_guard p h hp).2,(clip_guard q h hq).2]
  unfold increment gap
  ring

theorem pairRound_cost (le : L ≤ H) (h : H ≤ n/2) :
    pairRound p q n L H = cost p.a q.a (n/2) L H := by
  unfold pairRound cost
  rw [← Fin.sum_univ_eq_sum_range (fun i => increment p.a q.a L H (i+1))]
  exact sum_congr rfl fun i _ => pairAt_eq he hp hq le h i.isLt

theorem pairRound_eq (le : L ≤ H) (h : H ≤ n/2) :
    pairRound p q n L H = (p.a:ℝ)*q.a*(H - (L:ℝ))*((H - (L:ℝ))^2-1)/3 :=
  (pairRound_cost he hp hq le h).trans (cost_eq _ _ le h)

theorem pair_bound (hj : 0 < J) :
    (∑ i ∈ range J, pairRound p q n (Interlace.mesh n J i) (Interlace.mesh n J (i+1))) ≤
      Batch.coreRate ((p.a:ℝ)*q.a/6) J n * (n:ℝ)^3 := by
  by_cases hn : n = 0
  · subst n
    simp [pairRound]
  refine le_trans (le_of_eq ?_) (total_bound (Nat.cast_nonneg p.a) (Nat.cast_nonneg q.a)
    (Nat.pos_of_ne_zero hn) hj)
  refine sum_congr rfl fun i hi => pairRound_cost he hp hq (mesh_mono n J (Nat.le_succ i)) ?_
  exact (mesh_mono n J (mem_range.mp hi : i+1 ≤ J)).trans_eq (mesh_end n J hj)

end
end Global366.LevelClip
open Global366.LevelClip
#print axioms pairAt_eq
#print axioms pairRound_cost
#print axioms pairRound_eq
#print axioms pair_bound
