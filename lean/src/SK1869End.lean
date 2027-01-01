import SK1856End
import SK1558Norm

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


open Filter Real NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.RunFactors (Closing Singles Slot Frame)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns
open Erdos366.QuotientTerm Erdos366.DigitPrice Erdos366.DigitLifts
open scoped NumberField
variable {k e : ℕ} (B : Board L E G k e) (s : Fin (k+1))

open Module Erdos366.MarkerGate
omit [IsGalois ℚ E] in
theorem count1869 {N p : ℕ} {m : Fin N → L → Section1817 E}
    {i : Fin N} {R : List (Entry L E)} (u : Valid1852 G m i p R) (l : L) :
    log (Fintype.card (m i l).A) = ((used R l).card : ℝ) * log p := by
  obtain ⟨v,rfl,⟨sp,_,h⟩,_⟩ := u
  exact card1817 sp (over v) _ _ (h l)

theorem block1869 (b : Block B s) (q : ℕ) (m : Fin e → L → Section1817 E)
    (prod : ∀ l, (∏ i, ((m i l).value : E)) =
        if l = (pairOf B s b).1 then (q:E) else 1)
    (a : Fin G) (j : Fin (G^2)) (t : Fin (lengthOf B) → ℝ)
    (ok : ∀ i, Valid1852 G m i q (translated B s a j t (slot1851 B s b i))) (l : L) :
    (∑ i, log (Fintype.card (m i l).A)) =
      ∑ i, log (Fintype.card (Residue (m i l).toMultiplier)) := by
  let z : ℕ := if l = (pairOf B s b).1 then q else 1
  have hz : ∏ i, ((m i l).value : E) = (z:E) := by
    rw [prod]
    simp only [z,Nat.cast_ite,Nat.cast_one]
  have hc : ∏ i, (m i l).value = algebraMap ℤ (𝓞 E) (z:ℤ) := by
    apply RingOfIntegers.coe_injective
    simpa only [RingOfIntegers.coe_eq_algebraMap,map_prod,algebraMap_int_eq,eq_intCast,
      map_intCast,Int.cast_natCast,map_natCast] using hz
  have total : (∏ i, Fintype.card (Residue (m i l).toMultiplier)) = z^(finrank ℚ E) := by
    apply Nat.cast_injective (R:=ℤ)
    simp only [← norm1558,Nat.cast_prod,Nat.cast_pow,Int.natCast_natAbs]
    rw [← Finset.abs_prod,← map_prod,hc,Algebra.norm_algebraMap,RingOfIntegers.rank,
      abs_pow,abs_of_nonneg (Int.natCast_nonneg z)]
  have nz (i : Fin e) (_ : i ∈ Finset.univ) :
      (Fintype.card (Residue (m i l).toMultiplier):ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have each (i : Fin e) : log (Fintype.card (m i l).A) = log z := by
    rw [count1869 (ok i),slot1851,translated,addition_one,List.map_singleton,
      Erdos366.RunFactors.used_single]
    have leaf : (shift t (item B s a (b,order1851 B i))).leaf = (pairOf B s b).1 := rfl
    rw [leaf]
    by_cases hl : l = (pairOf B s b).1 <;> simp [z,hl]
  have deg : e = finrank ℚ E := by
    have he := Fintype.card_congr (order1851 B)
    rwa [Fintype.card_fin,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank] at he
  rw [← log_prod nz,← Nat.cast_prod,total,Nat.cast_pow,log_pow]
  simp only [each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,deg]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.count1869
#print axioms Erdos366.Skeleton.Neutral.block1869
