import SK1082End
import OAI.NumberTheory.Beal.Degree.Penalty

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

include hb hr in
theorem remove1083 (I : Sector) (z : ∀ j, X j → B)
    {C R t S N F l ε : ℝ} (α : ℝ)
    (hC : 0 ≤ C) (hc : C ≤ R) (hn : N + |F| ≤ R)
    (hS : max 1 (2*C) < S) (ht : t ≤ C*S) (hl : 0 < l) (hi : 0 < I.mass) (he : 0 < ε)
    (ok : ∀ᶠ j in U, (c j).Sep ∧ (A j).Typed I (z j) ∧
      (∀ x, (L j).av (z j x) ≤ exp (-((S^2-t)*l/b j))) ∧
      c j + Body.tap _ (up (-shift1081 t S N F)) (z j) = c j) :
    let m := I.mass / l
    let f := fun j k => ε * pen (m*exp (-2*α)) (b j) k
    mk U (fun j => (c j + (Leg.series _ (z j) 0).atSite (up (S^2))).cost (A j)) ≤
    mk U (fun j => (c j + (Leg.series _ (z j) (f j)).atSite (up (S^2))).cost (A j)) +
      const U (ε * cost1082 R m α S) := by
  intro m f
  obtain ⟨hg,hq,hs,hlow⟩ := strict1081 hC hc hn hS ht hl
  have h₀ := zero_lt_one.trans_le ((le_max_left 1 (2*C)).trans hS.le)
  have hh : -shift1081 t S N F < S^2 := lt_of_le_of_lt (neg_nonpos.mpr hg) (by positivity)
  have hm : 0 < m := div_pos hi hl
  have hp := zero_lt_one.trans hq
  have h := PenaltyTheory.bound U L b hr A c I z _ _ _ hh hs f
    (fun x => ε * PowerPrice.G (m * exp (-2*α)) x)
    (by rw [mass1082 h₀ hg hq hl]; exact (G_continuousAt _ (mul_pos hp hm)).const_mul ε)
    (by
      filter_upwards [ok] with j hj
      refine ⟨hj.1,hj.2.1,fun x => lt_of_le_of_lt (hj.2.2.1 x) ?_,?_,?_,?_⟩
      · exact exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_right hlow (hb j)))
      · simp [f]
      · exact fun _ _ h => mul_le_mul_of_nonneg_left (pen_mono _ (hb j) h) he.le
      · intro n inst k
        dsimp only [f]
        rw [← mul_expect]
        exact mul_le_mul_of_nonneg_left
          (expect_pen_le (mul_pos hm (exp_pos _)) (hb j) k 0) he.le)
  rw [mass1082 h₀ hg hq hl] at h
  refine h.trans (add_le_add ?_ le_rfl)
  apply Asymptotic.mk_mono
  filter_upwards [ok] with j hj
  rw [add_right_comm, hj.2.2.2]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.remove1083
