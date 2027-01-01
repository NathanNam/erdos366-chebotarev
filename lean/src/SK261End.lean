import SK261Single
import SK261Average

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


open Finset PowerPrice
open scoped BigOperators
attribute [local instance] Cone.costs
variable (p : Plan d G) (a : Fin p.A) (i : ↥d.positiveMass) (l : L)
local notation "ι₀" => algebraMap E (AlgebraicClosure E)
variable (D : PairData181)
local notation "U₀" => system196 D ι₀ (embedding196 E)
set_option maxHeartbeats 9000000

/-- The sum of the costs of separate coordinate experiments. Taps and
heights may change with the coordinate. No uniform cap on any one
coordinate is required. This does not assert joint cost additivity. -/
theorem costs261 (Z : Gauss.Zoom U₀) (v₀ : FinPlace E) (V : Finset (FinPlace E)) (z w : L × Gal(E/ℚ) × Band) {q t m n : ℝ}
    (hu : (p.current i).filter (fun r => r.1 = l) = {z,w})
    (hne : z.2.1 ≠ w.2.1) (hφ : ∀ φ : E →+* ℂ, z.2.1 = partner φ w.2.1)
    (hz : reciprocal d p z = (q,q+m)) (hw : reciprocal d p w = (t,t+n))
    (tap : Fin (batch G) → WindowPrice.TapList (p.pkt a (.inl (.inl i))).Ω) (top : Fin (batch G) → Fin 2 → ℝ) :
    (∑ k, cost261 d p a i l D Z v₀ V z w k (tap k) (top k)) ≤
      currentCharge d p a i l + (p.tag l).mass * batch G * terminal259 q t := by
  have h := expect_le_expect (s := univ) fun k _ =>
    single261 d p a i l D Z v₀ V z w hφ hz hw k (tap k) (top k)
  have : Nonempty (Fin (batch G)) := Fin.pos_iff_nonempty.mp (Nat.cast_pos.mp (batch_pos G))
  rw [← mul_expect,expect_add_distrib,Fintype.expect_const] at h
  have ht := h.trans (mul_le_mul_of_nonneg_left
    (average261 d p a i l z.2.1 (q:=q) (t:=t) (width261 d p z hz) (width261 d p w hw)) (p.tag l).mass_pos.le)
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin, div_le_iff₀ (batch_pos G)] at ht
  refine ht.trans_eq ?_
  rw [charge244 d p a i l z w hu hne hφ hz hw]
  dsimp only [target259]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.costs261
