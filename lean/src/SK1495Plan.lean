import SK1495Rate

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


def priced1495 : Prop :=
  ∀ l : Fin (G^40), ∃ (u w : Alphabet d → ℝ) (b : ℝ),
    (∀ j, close1495 lab C D m s k G (u j) (w j)) ∧
    price1493 d sys pr q M h (l.val+1) = (∑ j, u j) - b ∧
    price1493 d sys pr r (reserveRows187 d) 0 (l.val+1) = (∑ j, w j) - b

omit [IsGalois ℚ E] in
theorem exact1495 (hi : installation1493 d sys pr q r M h lab C D m s k) :
    priced1495 d sys pr q r M h lab C D m s k := by
  intro l
  obtain ⟨t,X,b,hx,hu,hw⟩ := hi l
  refine ⟨fun j => Erdos366.UniformStep.price lab (X j 0),
    fun j => Erdos366.UniformStep.price lab (X j (t j)),b,?_,hu,hw⟩
  intro j
  refine ⟨t j,X j,(hx j).1,(hx j).2,?_,?_⟩ <;>
    simp only [sub_self,abs_zero] <;> positivity

omit [IsGalois ℚ E] in
theorem basalCost1495
    (repr : Erdos366.PacketCosts.Represents sys lab) (hc : 0 < C) :
    ∀ᶠ G : ℕ in atTop, ∀ (q r : Factors1493 d pr G) (M : Rows d) (h : Fin (Count d) → ℝ),
    priced1495 d sys pr q r M h lab C D m s k →
    ∀ l : Fin (G^40), price1493 d sys pr q M h (l.val+1) ≤
      price1493 d sys pr r (reserveRows187 d) 0 (l.val+1) + (Count d:ℝ)*(9/(2*(G:ℝ))) := by
  filter_upwards [rate1495 repr hc D m s k] with G hG q r M h hx l
  obtain ⟨u,w,b,hx',ha,hb⟩ := hx l
  have hj (j : Alphabet d) := hG _ _ (hx' j)
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hj j)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at a
  rw [ha,hb]
  exact (sub_le_sub a le_rfl).trans_eq (by rw [add_sub_right_comm])


variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) {v : FinPlace E} (lab : ScaledModel v 0) (C : ℝ) (D m s k : ℕ)
    (Q : Offers1493 d pr cap G)

def fit1495 : Prop :=
  ∀ (i : Move1493 d G cap) (t : List (Move1493 d G cap)),
    (i::t).length < G → ∀ j : Fin (G^2),
    rotated1493 d p₀ pr (Q t i.j) (Q (i::t) j) i.M i.h ∧
    priced1495 d sys pr (Q t i.j) (Q (i::t) j) i.M i.h lab C D m s k


omit [IsGalois ℚ E] in
theorem fromFit1495 (hf : fit1493 d sys p₀ pr cap lab C D m s k Q) :
    fit1495 d sys p₀ pr cap lab C D m s k Q := by
  intro i t ht j
  exact ⟨(hf i t ht j).1, exact1495 d sys pr _ _ _ _ lab C D m s k (hf i t ht j).2⟩

omit [IsGalois ℚ E] in
theorem transition1495 (repr : Erdos366.PacketCosts.Represents sys lab) (hc : 0 < C) :
    ∀ᶠ G : ℕ in atTop, ∀ Q : Offers1493 d pr cap G,
    fit1495 d sys p₀ pr cap lab C D m s k Q →
    ∀ (i : Move1493 d G cap) (t : List (Move1493 d G cap)),
      (i::t).length < G → ∀ j : Fin (G^2),
      score1493 d sys p₀ pr (Q t i.j) i.M i.h ≤
        basal1493 d sys p₀ pr (Q (i::t) j) + error1493 d G := by
  filter_upwards [basalCost1495 d sys pr lab C D m s k repr hc,
    eventually_gt_atTop 0] with G hG hg F hf i t ht j
  obtain ⟨hr,hx⟩ := hf i t ht j
  let b := net1493 d sys p₀ pr (F (i::t) j) (reserveRows187 d) 0
  have he : prefixMean G (fun l => b l + error1493 d G) =
      basal1493 d sys p₀ pr (F (i::t) j) + error1493 d G :=
    (levelMeanAdd187 G b (fun _ => error1493 d G)).trans
      (congrArg (prefixMean G b + ·) (levelMeanConst187 hg _))
  refine le_trans ?_ he.le
  apply levelMeanMono187
  intro l
  dsimp only [b,net1493]
  rw [rotate1493 d p₀ pr _ _ i.M i.h hr (l.val+1)]
  exact (sub_le_sub (hG _ _ _ _ hx l) le_rfl).trans_eq (by rw [add_sub_right_comm]; rfl)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.priced1495
#print axioms Erdos366.Skeleton.Neutral.exact1495
#print axioms Erdos366.Skeleton.Neutral.basalCost1495
#print axioms Erdos366.Skeleton.Neutral.fit1495
#print axioms Erdos366.Skeleton.Neutral.fromFit1495
#print axioms Erdos366.Skeleton.Neutral.transition1495
