import SK1531End
import SK228End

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


open Global366.GainLink.Packet
open scoped BigOperators
set_option maxHeartbeats 4000000
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (q : Factors1493 d pr G) (l : ℕ)

omit [IsGalois ℚ E] in
theorem flatPrice1538 (t : ℝ) :
    linear203 (tariff1493 d q.p p₀ (reserveRows187 d) (q.width l)) 0 (fun _ => t) =
      t * shiftSlope187 (XZ d q.p) pr l (Fintype.card (Current d)) (reserveDepth d p₀ G) := by
  have he := normalized1493 (fun a j => q.width l a + selectedWidth187 d p₀ G (reserveRows187 d) j)
    (fun _ _ => t)
  rw [Fintype.card_fin,Fintype.card_fin] at he
  refine he.trans ?_
  have ha : (q.p.A:ℝ) ≠ 0 := (Nat.cast_pos.mpr q.p.many).ne'
  rw [div_eq_iff ha]
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    fixed212 d p₀ G _ (reserveBij187 d),q.total,shiftSlope187,Count]
  ring

omit [IsGalois ℚ E] in
theorem initialNet1538 (t ε : ℝ) (ht : ∀ a, q.p.floor a = t)
    (h : ∀ a c, t * chargeWidth228 d q.p pr l (reserveDepth d p₀ G) a c - ε ≤
      pieceNet228 d q.p sys pr l t a c) :
    -(Count d:ℝ)*ε ≤ net1493 d sys p₀ pr q (reserveRows187 d) 0 l := by
  have he := priceAt228 d q.p id sys pr l _ (reserveBij187 d).1 t
  have ha : 0 < (q.p.A:ℝ) := Nat.cast_pos.mpr q.p.many
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun a _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun c _ => h a c
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  simp only [net1493,Pi.zero_apply,add_zero,ht]
  rw [flatPrice1538,← totalWidth228]
  change _ ≤ value228 (XZ d q.p) sys pr l (reserveRows187 d)
    (debit228 d q.p id sys pr l) (fun _ => t) - _
  rw [show value228 (XZ d q.p) sys pr l (reserveRows187 d)
    (debit228 d q.p id sys pr l) (fun _ => t) =
      (∑ a, ∑ c, pieceNet228 d q.p sys pr l t a c) / q.p.A from he]
  rw [le_sub_iff_add_le,le_div_iff₀ ha]
  refine le_trans (le_of_eq ?_) hs
  unfold Count
  field_simp
  ring

omit [IsGalois ℚ E] in
theorem emptyFloor1538 {cap W : ℝ}
    (a : Array1497Wide d p₀ ([] : List (Move1493Wide d G cap)) W) :
    ∀ j, a.p.floor j = (G:ℝ)^6 := by
  intro j
  rw [a.top]
  simp [levels1497Wide,past1497]

omit [IsGalois ℚ E] in
theorem initialMean1538 {cap W : ℝ}
    (a : Array1497Wide d p₀ ([] : List (Move1493Wide d G cap)) W)
    (hg : 0 < G) (ε : ℝ) (h : ∀ l ≤ G^40, ∀ j c,
      (G:ℝ)^6 * chargeWidth228 d a.p pr l (reserveDepth d p₀ G) j c - ε ≤
        pieceNet228 d a.p sys pr l ((G:ℝ)^6) j c) :
    -(Count d:ℝ)*ε ≤ basal1493 d sys p₀ pr (asFactors1497Wide d p₀ pr [] a) := by
  refine (levelMeanConst187 hg _).symm.le.trans ?_
  apply levelMeanMono187
  intro l
  exact initialNet1538 d sys p₀ pr _ _ _ _ (emptyFloor1538 d p₀ a)
    (h _ (Nat.succ_le_of_lt l.isLt))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.flatPrice1538
#print axioms Erdos366.Skeleton.Neutral.initialNet1538
#print axioms Erdos366.Skeleton.Neutral.emptyFloor1538
#print axioms Erdos366.Skeleton.Neutral.initialMean1538
