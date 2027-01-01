import SK1089End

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
theorem cutLoss1090
    (hC : 0 ≤ C) (hc : C ≤ R) (hn : ∀ i, N i + |F i| ≤ R)
    (hS : max 1 (2*C) < S) (ht : ∀ i, t i ≤ C*S) (hl : ∀ i, 0 < l i)
    (hi : ∀ i, 0 < (I i).mass) (he : 0 < ε)
    (ok : ∀ᶠ j in U, (c j).Sep ∧ ∀ i, (A j).Typed (I i) (z j i) ∧
      (∀ x, (L j).av (z j i x) ≤ exp (-((S^2-t i)*l i/b j))) ∧
      c j + Body.tap _ (up (-shift1081 (t i) S (N i) (F i))) (z j i) = c j) :
    let m := fun i => (I i).mass / l i
    let P := fun g : Ω → D → ℕ → ℝ =>
      Asymptotic.mk U (fun j => (short1088 (L j) (c j) (z j) (S^2) (g j) (last999 (b j))).cost (A j))
    P 0 - P (fun j => charges m α (b j) ε) ≤
      const U (ε * ∑ i, cost1082 R (m i) α S) := by
  intro m P
  let a := fun i => -shift1081 (t i) S (N i) (F i)
  let d := fun i => (S^2-t i)*l i
  have hd : ∀ i, 0 < d i := by
    intro i
    obtain ⟨_,_,hp,hlt⟩ := strict1081 hC hc (hn i) hS (ht i) (hl i)
    exact hp.trans hlt
  have hx (g : Ω → D → ℕ → ℝ) (h : ∀ j i, g j i 0 = 0)
      (hm : ∀ j i, Monotone (g j i)) :
      P g = Asymptotic.mk U (fun j => (pile1084 (L j) (c j) (z j) (S^2) (g j)).cost (A j)) :=
    exact1089 U L b hb hr A c z (S^2) a d g hd h hm (ok.mono fun _ hj =>
      ⟨hj.1,fun i => (hj.2 i).2⟩)
  rw [hx 0 (fun _ _ => rfl) (fun _ _ => monotone_const),
    hx (fun j => charges m α (b j) ε) (fun _ _ => charges_zero ..)
      (fun j i => charges_mono _ _ (hb j) he.le i)]
  exact joint1085 U L b hb hr A c I z N F l t α hC hc hn hS ht hl hi he ok

theorem limit1090 (R : ℝ) (hl : ∀ i, 0 < l i) (hi : ∀ i, 0 < (I i).mass) :
    Tendsto (fun S => ∑ i, cost1082 R ((I i).mass/l i) α S) atTop
      (𝓝 (∑ i, (I i).mass/l i * lossRate α)) :=
  tendsto_finsetSum univ fun i _ => tend1082 R α (div_pos (hi i) (hl i))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cutLoss1090
#print axioms Erdos366.Skeleton.Neutral.limit1090
