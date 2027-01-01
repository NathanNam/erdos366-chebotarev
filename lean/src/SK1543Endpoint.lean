import SK1529Scope
import SK229End
import SK263Clip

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
set_option maxHeartbeats 7200000
set_option maxRecDepth 22000
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (q : Factors1493 d pr G) (M : Rows d) (l : ℕ)

omit [IsGalois ℚ E] in
theorem flat1543 (hM : Function.Bijective M.mulVec) (t : ℝ) :
    linear203 (tariff1493 d q.p p₀ M (q.width l)) 0 (fun _ => t) =
      t * shiftSlope187 (XZ d q.p) pr l (Fintype.card (Current d)) (reserveDepth d p₀ G) := by
  have he := normalized1493 (fun a j => q.width l a + selectedWidth187 d p₀ G M j)
    (fun _ _ => t)
  rw [Fintype.card_fin,Fintype.card_fin] at he
  refine he.trans ?_
  have ha : (q.p.A:ℝ) ≠ 0 := (Nat.cast_pos.mpr q.p.many).ne'
  rw [div_eq_iff ha]
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    fixed212 d p₀ G M hM,q.total,shiftSlope187,Count]
  ring

omit [IsGalois ℚ E] in
theorem low1543 (hM : Function.Bijective M.mulVec) (t ε : ℝ)
    (h : ∀ a c, pieceNet228 d q.p sys pr l t a c ≤
      t * chargeWidth228 d q.p pr l (reserveDepth d p₀ G) a c + ε) :
    value228 (XZ d q.p) sys pr l M (debit228 d q.p id sys pr l) (fun _ => t) -
      linear203 (tariff1493 d q.p p₀ M (q.width l)) 0 (fun _ => t) ≤ (Count d:ℝ)*ε := by
  have he := priceAt228 d q.p id sys pr l M hM.1 t
  have ha : 0 < (q.p.A:ℝ) := Nat.cast_pos.mpr q.p.many
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun a _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun c _ => h a c
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [flat1543 d p₀ pr q M l hM,← totalWidth228]
  rw [show value228 (XZ d q.p) sys pr l M (debit228 d q.p id sys pr l) (fun _ => t) =
      (∑ a, ∑ c, pieceNet228 d q.p sys pr l t a c) / q.p.A from he]
  rw [sub_le_iff_le_add,div_le_iff₀ ha]
  refine hs.trans_eq ?_
  unfold Count
  field_simp
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.flat1543
#print axioms Erdos366.Skeleton.Neutral.low1543
