import SK231Packet
import SK230Heat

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



open WindowPrice
open scoped BigOperators
variable (p : Plan d G)

variable {B R : ℝ} {k : ℕ} (hB : 0 < B) (hR : 0 ≤ R)
  (hs : oldBands d p B k) (hh : heights d p B)
  (ht : ∀ l, (p.tag l).mass ≤ 2*p.out.mass)
  (hψ : ∀ l J (G : ℕ), 1/B ≤ Calibration.logSize J →
    let I := expanded d l J 1 one_pos G
    WindowPrice.psi (I.lo/I.hi) ≤ R)
include hB hR hs hh ht hψ

omit [IsGalois ℚ E] in
theorem total231 (v : FinPlace E) :
    heat230 d p (C := Current d) (fun x => Sum.inr (Sum.inr x)) v ≤
      (2 * Fintype.card (Current d) / v.place.weight) * (B * G) *
        (Real.exp 1 / Real.exp G) * (R + (B*(G:ℝ)^100+1)) := by
  let j : Current d → Alphabet d := fun x => Sum.inr (Sum.inr x)
  let r := restrictTo d p j
  let U := (B*G) * (batch G:ℝ) * ((2*p.out.mass) * (Real.exp 1 / Real.exp G) *
    (R+(B*(G:ℝ)^100+1)))
  have ha (a : Fin p.A) (c : Current d) :
      windows d p a (j c) ((G:ℝ)^300) p.κ₀ p.pos (now d p (j c)) = 0 := by
    have hc : now d p (j c) = ∅ := rfl
    simp only [hc,windows,Finset.sum_empty]
  have hb : p.κ₀ * r.markers.fee ≤ ∑ _a : Fin p.A, ∑ _c : Current d, U := by
    change p.κ₀ * (∑ a, ∑ c, project d p j a c
      (windows d p a (j c) ((G:ℝ)^300) p.κ₀ p.pos (now d p (j c)) +
        windows d p a (j c) ((G:ℝ)^300) 1 one_pos (p.old a))).fee ≤ _
    simp only [ha,zero_add,map_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ =>
      packet231 d p hB hR hs hh ht hψ a c
  rw [heat230,← mul_div_assoc]
  refine le_trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hb v.place.weight_pos.le)
      (mul_pos (mul_pos (Nat.cast_pos.mpr r.many) (batch_pos G)) r.out.mass_pos).le) ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hA : 0 < (p.A:ℝ) := Nat.cast_pos.mpr p.many
  have hq : 0 < (batch G:ℝ) := batch_pos G
  have ho := p.out.mass_pos
  have hv := v.place.weight_pos
  rw [show normalizer r = (p.A:ℝ) * batch G * p.out.mass from rfl]
  exact le_of_eq (by unfold U;field_simp)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.total231
