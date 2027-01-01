import SK1172Shift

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


section
open Gauss Degree PowerPrice Finset Asymptotic Real
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Degree.penaltyTheory
set_option maxHeartbeats 5000000
set_option maxRecDepth 64000

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes} {Ω : Type} (U : Ultrafilter Ω)
    (L : Ω → LocalModel B p) (b : Ω → ℝ) (hb : ∀ j, 0 < b j) (hr : Rate U L b)
    {X : Ω → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) (c : ∀ j, Body (L j).lab (X j))
    {S ε : ℝ}

include hb hr in
theorem one1172 (I : Sector) (z : ∀ j, X j → B) (l α : ℝ) (site : Ω → Plane)
    (hS : 1 < S) (hl : 0 < l) (he : 0 < ε)
    (ok : ∀ᶠ j in U, (c j).Sep ∧ (A j).Typed I (z j) ∧
      (∀ x, (L j).av (z j x) ≤ exp (-(S^2*l/b j))) ∧
      ∀ q : Body (L j).lab (X j),
        (c j + q + Body.tap _ (up (-S) - (up (S^2) - site j)) (z j)).cost (A j) =
          (c j + q).cost (A j)) :
    let m := I.mass/l
    let P := fun f : Ω → ℕ → ℝ => Asymptotic.mk U (fun j =>
      (c j + (cut1086 (L j).lab (z j) (last999 (b j)) (f j)).atSite (site j)).cost (A j))
    P 0 - P (fun j k => ε * pen (m*exp (-2*α)) (b j) k) ≤
      const U (ε * cost1082 1 m α S) := by
  intro m P
  let p₀ := fun j => up (S^2) - site j
  let c' := fun j => (c j).shift (p₀ j)
  have hp := zero_lt_one.trans hS
  have h := freeLoss1094 U L b hb hr A c' (fun _ : Unit => I) (fun j _ => z j)
    (fun _ => 1) (fun _ => 0) (fun _ => l) (fun _ => 0) α
    (C:=0) (R:=1) (S:=S) le_rfl zero_le_one (fun _ => by simp)
    (by simpa using hS) (fun _ => by simp) (fun _ => hl) (fun _ => I.mass_pos) he (by
      filter_upwards [ok] with j hj
      refine ⟨hj.1.shift _,fun _ => ⟨hj.2.1,?_,?_⟩⟩
      · rw [sub_zero]
        exact hj.2.2.1
      · rw [show shift1081 0 S 1 0 = S by simp [shift1081,hp.le]]
        exact push1172 (A j) (c j) hj.1 (p₀ j) _ _ hj.2.2.2)
  simp only [short1088,Fintype.sum_unique] at h
  refine Eq.trans_le ?_ h
  unfold P
  rw [← Asymptotic.mk_sub,← Asymptotic.mk_sub]
  apply Asymptotic.mk_congr
  filter_upwards [ok] with j hj
  have hd := drift1172 (A j) (c j) hj.1 (p₀ j)
    (cut1086 (L j).lab (z j) (last999 (b j)) 0)
    (cut1086 (L j).lab (z j) (last999 (b j)) (fun k => ε * pen (m*exp (-2*α)) (b j) k)) (up (S^2))
  rw [show up (S^2) - p₀ j = site j from sub_sub_cancel _ _] at hd
  exact hd.symm
end

section
open Gauss Degree PowerPrice Finset Asymptotic Real
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Degree.penaltyTheory
set_option maxHeartbeats 5000000
set_option maxRecDepth 64000

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes} {Ω : Type} (U : Ultrafilter Ω)
    (L : Ω → LocalModel B p) (b : Ω → ℝ) (hb : ∀ j, 0 < b j) (hr : Rate U L b)
    {X : Ω → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) (c : ∀ j, Body (L j).lab (X j))
    {S ε : ℝ}

variable {J : Type} [Fintype J] (I : J → Sector) (z : ∀ j, J → X j → B) (l : J → ℝ)
    (site : Ω → J → Plane) (M : J → Prop)

def masked1172 (M : J → Prop) (m : J → ℝ) (α b ε : ℝ) (i : J) : ℕ → ℝ :=
  if M i then charges m α b ε i else 0

include hb hr in
theorem many1172 (α : ℝ) (hS : 1 < S) (hl : ∀ i, M i → 0 < l i) (he : 0 < ε)
    (ok : ∀ᶠ j in U, (c j).Sep ∧ ∀ i, M i →
      (A j).Typed (I i) (z j i) ∧
      (∀ x, (L j).av (z j i x) ≤ exp (-(S^2*l i/b j))) ∧
      ∀ q : Body (L j).lab (X j),
        (c j + q + Body.tap _ (up (-S) - (up (S^2) - site j i)) (z j i)).cost (A j) =
          (c j + q).cost (A j)) :
    let m := fun i => (I i).mass / l i
    let P := fun f : Ω → J → ℕ → ℝ => Asymptotic.mk U (fun j =>
      (c j + ∑ i, (cut1086 (L j).lab (z j i) (last999 (b j)) (f j i)).atSite (site j i)).cost (A j))
    P 0 - P (fun j => masked1172 M m α (b j) ε) ≤
      const U (ε * ∑ i, if M i then cost1082 1 (m i) α S else 0) := by
  intro m P
  rw [mul_sum,map_sum]
  refine telescope288 P (fun j => masked1172 M m α (b j) ε)
    (fun i => const U (ε * (if M i then cost1082 1 (m i) α S else 0))) ?_
  intro i f g hf hg hgf
  by_cases h : M i
  · let other := fun j => ∑ k ∈ univ.erase i,
      (cut1086 (L j).lab (z j k) (last999 (b j)) (f j k)).atSite (site j k)
    let c' := fun j => c j + other j
    let P' := fun r : Ω → ℕ → ℝ => Asymptotic.mk U (fun j =>
      (c' j + (cut1086 (L j).lab (z j i) (last999 (b j)) (r j)).atSite (site j i)).cost (A j))
    have e (r : Ω → J → ℕ → ℝ) (hr' : ∀ j k, k ≠ i → r j k = f j k) :
        P r = P' (fun j => r j i) := by
      apply congrArg (Asymptotic.mk U)
      funext j
      dsimp only [c',other]
      rw [← sum_erase_add _ _ (mem_univ i),← add_assoc]
      exact congrArg (fun q : Body (L j).lab (X j) =>
        (c j + q + (cut1086 (L j).lab (z j i) (last999 (b j)) (r j i)).atSite (site j i)).cost (A j))
        (sum_congr rfl fun k hk => by rw [hr' j k (mem_erase.mp hk).1])
    rw [e f (fun _ _ _ => rfl),e g hgf,ite_eq_left h,funext hf,funext hg,← sub_le_iff_le_add']
    simp only [masked1172,ite_eq_left h]
    refine one1172 U L b hb hr A c' (I i) (fun j => z j i) (l i) α
      (fun j => site j i) hS (hl i h) he ?_
    filter_upwards [ok] with j hj
    have hi := hj.2 i h
    refine ⟨hj.1.add_right _, hi.1, hi.2.1, fun q => ?_⟩
    dsimp only [c']
    rw [add_assoc (c j) (other j) q]
    exact hi.2.2 _
  · have eq : g = f := by
      funext j k
      by_cases hki : k = i
      · subst k
        rw [hf,hg,masked1172,ite_eq_right h]
      exact hgf j k hki
    rw [eq,ite_eq_right h,mul_zero,map_zero,add_zero]
end


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.one1172
#print axioms Erdos366.Skeleton.Neutral.masked1172
#print axioms Erdos366.Skeleton.Neutral.many1172
