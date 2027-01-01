import SK1500End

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
open Global366.GainLink.Packet Erdos366.LinearGate
set_option maxHeartbeats 650000
set_option maxRecDepth 20000

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493 d G cap))
  (x₀ : Move1493 d G cap) (q : Array1497 d p₀ t W)

omit [IsGalois ℚ E] in
theorem bounded1507 (hp : 0 < cap) (hg : 0 < G)
    (hG : (G:ℝ)^6 + (G:ℝ)*cap ≤ testTop G) (z : Fin q.p.A × Alphabet d) :
    0 ≤ depth1498 d p₀ t q x₀.h z ∧ depth1498 d p₀ t q x₀.h z ≤ testTop G := by
  have h (i : Fin (G-1)) := levelsRange1497 d t hp i (q.word z.1 i)
  have hx := x₀.range ((reserveOrder187 d).symm z.2)
  rw [depth1498, q.top, add_assoc]
  refine ⟨add_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg fun i _ => (h i).1) hx.1), ?_⟩
  refine (add_le_add le_rfl (add_le_add (Finset.sum_le_sum fun i _ => (h i).2) hx.2)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (show 1 ≤ G from hg), Nat.cast_one, sub_mul, one_mul, sub_add_cancel]
  exact hG

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bounded1507
