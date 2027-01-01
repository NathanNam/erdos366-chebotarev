import SK1084End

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
theorem joint1085
    (hC : 0 ≤ C) (hc : C ≤ R) (hn : ∀ i, N i + |F i| ≤ R)
    (hS : max 1 (2*C) < S) (ht : ∀ i, t i ≤ C*S) (hl : ∀ i, 0 < l i)
    (hi : ∀ i, 0 < (I i).mass) (he : 0 < ε)
    (ok : ∀ᶠ j in U, (c j).Sep ∧ ∀ i, (A j).Typed (I i) (z j i) ∧
      (∀ x, (L j).av (z j i x) ≤ exp (-((S^2-t i)*l i/b j))) ∧
      c j + Body.tap _ (up (-shift1081 (t i) S (N i) (F i))) (z j i) = c j) :
    let m := fun i => (I i).mass / l i
    let P := fun g : Ω → D → ℕ → ℝ =>
      Asymptotic.mk U (fun j => (pile1084 (L j) (c j) (z j) (S^2) (g j)).cost (A j))
    P 0 - P (fun j => charges m α (b j) ε) ≤
      const U (ε * ∑ i, cost1082 R (m i) α S) := by
  intro m P
  rw [mul_sum,map_sum]
  refine telescope288 P (fun j => charges m α (b j) ε)
    (fun i => const U (ε * cost1082 R (m i) α S)) ?_
  intro i f g hf hg hgf
  let c' := fun j => except1084 (L j) (c j) (z j) (S^2) (f j) i
  have h := remove1083 U L b hb hr A c' (I i) (fun j => z j i) α
    hC hc (hn i) hS (ht i) (hl i) (hi i) he (by
      filter_upwards [ok] with j hj
      have hkeep := keep1084 (L j) (c j) (z j) (S^2) (f j) i hj.1 _ (hj.2 i).2.2
      exact ⟨hkeep.1,(hj.2 i).1,(hj.2 i).2.1,hkeep.2⟩)
  refine Eq.trans_le ?_ (h.trans_eq (congrArg (· + _) ?_))
  · apply congrArg (Asymptotic.mk U)
    funext j
    rw [show c' j = except1084 (L j) (c j) (z j) (S^2) (f j) i from rfl,
      replace1084 _ _ _ _ _ _ (f j) (fun _ _ => rfl) (hf j)]
  · apply congrArg (Asymptotic.mk U)
    funext j
    exact congrArg (fun c₀ : Body (L j).lab (X j) => c₀.cost (A j))
      (replace1084 (L j) (c j) (z j) (S^2) (f j) i (g j) (hgf j) (hg j))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.joint1085
