import SK1493History
import SK1493Rotation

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
    (cap : ℝ) {v : FinPlace E} (lab : ScaledModel v 0) (C : ℝ) (D m s k : ℕ)
    (Q : Offers1493 d pr cap G)

def fit1493 : Prop :=
  ∀ (i : Move1493 d G cap) (t : List (Move1493 d G cap)),
    (i::t).length < G → ∀ j : Fin (G^2),
    rotated1493 d p₀ pr (Q t i.j) (Q (i::t) j) i.M i.h ∧
    installation1493 d sys pr (Q t i.j) (Q (i::t) j) i.M i.h lab C D m s k

def error1493 (G : ℕ) := (Count d:ℝ)*(9/(2*(G:ℝ)))

omit [IsGalois ℚ E] in
theorem transition1493 (repr : Erdos366.PacketCosts.Represents sys lab) (hc : 0 < C) :
    ∀ᶠ G : ℕ in atTop, ∀ Q : Offers1493 d pr cap G,
    fit1493 d sys p₀ pr cap lab C D m s k Q →
    ∀ (i : Move1493 d G cap) (t : List (Move1493 d G cap)),
      (i::t).length < G → ∀ j : Fin (G^2),
      score1493 d sys p₀ pr (Q t i.j) i.M i.h ≤
        basal1493 d sys p₀ pr (Q (i::t) j) + error1493 d G := by
  filter_upwards [basalCost1493 d sys pr lab C D m s k repr hc,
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
#print axioms Erdos366.Skeleton.Neutral.fit1493
#print axioms Erdos366.Skeleton.Neutral.error1493
#print axioms Erdos366.Skeleton.Neutral.transition1493
