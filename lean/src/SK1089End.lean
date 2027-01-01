import SK1088End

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


open Gauss Degree PowerPrice Finset Asymptotic Real
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Degree.penaltyTheory
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes} {Ω : Type} (U : Ultrafilter Ω)
    (L : Ω → LocalModel B p) (b : Ω → ℝ) (hb : ∀ j, 0 < b j) (hr : Rate U L b)
    {X : Ω → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) (c : ∀ j, Body (L j).lab (X j))
set_option maxHeartbeats 1300000
set_option maxRecDepth 36000

variable {D : Type} [Fintype D] (z : ∀ j, D → X j → B)
    (H : ℝ) (a d : D → ℝ)

include hb hr in
theorem exact1089 (f : Ω → D → ℕ → ℝ) (hd : ∀ i, 0 < d i)
    (h : ∀ j i, f j i 0 = 0) (hm : ∀ j i, Monotone (f j i))
    (ok : ∀ᶠ j in U, (c j).Sep ∧ ∀ i,
      (∀ x, (L j).av (z j i x) ≤ exp (-(d i/b j))) ∧
      c j + Body.tap _ (up (a i)) (z j i) = c j) :
    Asymptotic.mk U (fun j => (short1088 (L j) (c j) (z j) H (f j) (last999 (b j))).cost (A j)) =
    Asymptotic.mk U (fun j => (pile1084 (L j) (c j) (z j) H (f j)).cost (A j)) := by
  have herr : Asymptotic.mk U (fun j => error1088 a d H (b j)) = 0 := by
    apply Asymptotic.mk_eq_zero.mpr
    have hh := tendsto_finsetSum (univ : Finset D) fun i _ =>
      (boseCost_tendsto_atTop (dist (up (a i)) (up H))).comp (hr.1.atTop_mul_const (hd i))
    simpa only [Function.comp_def,sum_const_zero,error1088] using hh
  have hall := ok.mono fun j hj =>
    both1088 (L j) (A j) (c j) (z j) H (f j) a d (hb j) hd hj.1
      (fun i => (hj.2 i).1) (fun i => (hj.2 i).2) (h j) (hm j)
  refine le_antisymm (Asymptotic.mk_mono (hall.mono fun _ h₁ => h₁.1)) ?_
  have h₂ := Asymptotic.mk_mono (hall.mono fun _ h₁ => h₁.2)
  rw [Asymptotic.mk_add,herr,add_zero] at h₂
  exact h₂

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.exact1089
