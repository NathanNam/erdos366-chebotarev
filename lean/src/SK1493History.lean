import SK1493Select
import CY11History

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


open scoped BigOperators
open Global366.GainLink.Packet
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (q r : Factors1493 d pr G) (M : Rows d) (h : Fin (Count d) → ℝ)

variable {v : FinPlace E} (lab : ScaledModel v 0) (C : ℝ) (D m s k : ℕ)

def price1493 (l : ℕ) :=
  value228 (XZ d q.p) sys pr l M (debit228 d q.p id sys pr l)
    (fun z => q.p.floor z.1 + h z.2)

def installation1493 : Prop :=
  ∀ l : Fin (G^40), ∃ (t : Alphabet d → ℕ) (X : Alphabet d → ℕ → Erdos366.UniformStep.Stage E G)
    (b : ℝ),
    (∀ j, t j ≤ G^k ∧ Erdos366.UniformStep.History C D m s (t j) (X j)) ∧
    price1493 d sys pr q M h (l.val+1) =
      (∑ j, Erdos366.UniformStep.price lab (X j 0)) - b ∧
    price1493 d sys pr r (reserveRows187 d) 0 (l.val+1) =
      (∑ j, Erdos366.UniformStep.price lab (X j (t j))) - b

omit [IsGalois ℚ E] in
theorem basalCost1493
    (repr : Erdos366.PacketCosts.Represents sys lab) (hc : 0 < C) :
    ∀ᶠ G : ℕ in atTop, ∀ (q r : Factors1493 d pr G) (M : Rows d) (h : Fin (Count d) → ℝ),
    installation1493 d sys pr q r M h lab C D m s k →
    ∀ l : Fin (G^40), price1493 d sys pr q M h (l.val+1) ≤
      price1493 d sys pr r (reserveRows187 d) 0 (l.val+1) + (Count d:ℝ)*(9/(2*(G:ℝ))) := by
  filter_upwards [Erdos366.UniformStep.uniform_level repr hc D m s k 1] with G hG q r M h hx l
  obtain ⟨t,X,b,hx',ha,hb⟩ := hx l
  have hj (j : Alphabet d) := (hG _ (hx' j).1 _ (hx' j).2).2
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hj j)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,Real.rpow_one] at a
  rw [ha,hb]
  exact (sub_le_sub a le_rfl).trans_eq (by rw [add_sub_right_comm])


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.price1493
#print axioms Erdos366.Skeleton.Neutral.installation1493
#print axioms Erdos366.Skeleton.Neutral.basalCost1493
