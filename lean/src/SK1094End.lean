import SK1093End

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

variable {D : Type} [Fintype D] (I : D → Sector) (z : ∀ j, D → X j → B)
    {C R S ε : ℝ} (N F l t : D → ℝ) (α : ℝ)

include hb hr in
theorem freeLoss1094
    (hC : 0 ≤ C) (hc : C ≤ R) (hn : ∀ i, N i + |F i| ≤ R)
    (hS : max 1 (2*C) < S) (ht : ∀ i, t i ≤ C*S) (hl : ∀ i, 0 < l i)
    (hi : ∀ i, 0 < (I i).mass) (he : 0 < ε)
    (ok : ∀ᶠ j in U, (c j).Sep ∧ ∀ i, (A j).Typed (I i) (z j i) ∧
      (∀ x, (L j).av (z j i x) ≤ exp (-((S^2-t i)*l i/b j))) ∧
      ∀ q : Body (L j).lab (X j),
        (c j + q + Body.tap _ (up (-shift1081 (t i) S (N i) (F i))) (z j i)).cost (A j) =
          (c j + q).cost (A j)) :
    let m := fun i => (I i).mass / l i
    let P := fun g : Ω → D → ℕ → ℝ =>
      Asymptotic.mk U (fun j => (short1088 (L j) (c j) (z j) (S^2) (g j) (last999 (b j))).cost (A j))
    P 0 - P (fun j => charges m α (b j) ε) ≤
      const U (ε * ∑ i, cost1082 R (m i) α S) := by
  intro m P
  let a := fun i => -shift1081 (t i) S (N i) (F i)
  let c' := fun j => include1093 (c j) a (z j)
  have eq (g : Ω → D → ℕ → ℝ) : P g =
      Asymptotic.mk U (fun j => (short1088 (L j) (c' j) (z j) (S^2) (g j)
        (last999 (b j))).cost (A j)) := by
    apply Asymptotic.mk_congr
    filter_upwards [ok] with j hj
    exact (preserve1093 (A j) (c j) a (z j) (fun i => (hj.2 i).2.2)
      (∑ i, (cut1086 (L j).lab (z j i) (last999 (b j)) (g j i)).atSite (up (S^2)))).symm
  rw [eq 0,eq (fun j => charges m α (b j) ε)]
  refine cutLoss1090 U L b hb hr A c' I z N F l t α hC hc hn hS ht hl hi he ?_
  filter_upwards [ok] with j hj
  exact ⟨hj.1.add_right _, fun i => ⟨(hj.2 i).1,(hj.2 i).2.1,hold1093 (c j) a (z j) i⟩⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.freeLoss1094
