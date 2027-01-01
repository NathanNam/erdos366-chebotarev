import SK228End
import SK212End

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
set_option maxHeartbeats 4300000
set_option maxRecDepth 18000

variable (p : Plan d G) (sys : WindowPrice.System E) (p₀ : ℕ → ℕ)
  (pr : Finset Nat.Primes) (l : ℕ) (M M₀ : Rows d)

theorem normalized1493 {B C : Type} [Fintype B] [Fintype C]
    (w h : B → C → ℝ) :
    linear203 (fun z : B × C => (Fintype.card C:ℝ) * w z.1 z.2) 0
      (fun z => h z.1 z.2) =
      (∑ a, ∑ j, h a j * w a j) / Fintype.card B := by
  rcases isEmpty_or_nonempty C with hc|hc
  · simp [linear203]
  have hC : (Fintype.card C:ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp only [linear203,zero_add,Fintype.expect_eq_sum_div_card,Fintype.card_prod,
    Nat.cast_mul,Fintype.sum_prod_type,mul_left_comm _ (Fintype.card C:ℝ),← Finset.mul_sum]
  rw [mul_comm (Fintype.card B:ℝ),mul_div_mul_left _ _ hC]

def tariff1493 (u : Fin p.A → ℝ) (z : Fin p.A × Fin (Count d)) : ℝ :=
  (Count d : ℝ) * (u z.1 + selectedWidth187 d p₀ G M z.2)

omit [IsGalois ℚ E] in
theorem predicted1493 (hM : Function.Bijective M.mulVec)
    (h₀ : Function.Bijective M₀.mulVec) (u : Fin p.A → ℝ)
    (hu : ∑ a, u a = (p.A:ℝ) * fee (XZ d p) pr l) (h : Fin (Count d) → ℝ) :
    prediction d (XZ d p) p₀ pr l M h =
      linear203 (tariff1493 d p p₀ M u) 0 (fun z => p.floor z.1 + h z.2) -
      linear203 (tariff1493 d p p₀ M₀ u) 0
        (fun z => p.floor z.1 + (0 : Fin (Count d) → ℝ) z.2) := by
  have hc (N : Rows d) (y : Fin (Count d) → ℝ) :
      linear203 (tariff1493 d p p₀ N u) 0 (fun z => p.floor z.1 + y z.2) =
      (∑ a, ∑ j, (p.floor a + y j) * (u a + selectedWidth187 d p₀ G N j)) / p.A := by
    have hh := normalized1493 (fun a j => u a + selectedWidth187 d p₀ G N j)
      (fun a j => p.floor a + y j)
    rw [Fintype.card_fin,Fintype.card_fin] at hh
    exact hh
  rw [hc,hc,← sub_div]
  simp only [Pi.zero_apply,add_zero,← Finset.sum_sub_distrib]
  rw [avgLevel187 _ _ h ((fixed212 d p₀ G M₀ h₀).trans (fixed212 d p₀ G M hM).symm)
    u p.floor _ hu p.many]
  exact Finset.sum_congr rfl fun j _ => by rw [selectedWidth187,← add_sub_assoc]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.normalized1493
#print axioms Erdos366.Skeleton.Neutral.tariff1493
#print axioms Erdos366.Skeleton.Neutral.predicted1493
