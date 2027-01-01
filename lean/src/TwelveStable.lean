import TwelveFourth
import TwelveOpenJoint

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  {x y : F} {T : Family F} {n : ℕ} {ε τ : ℝ}
variable {a b M : ℕ} {R : Idx → ℂ} {Z : F} {U : Idx → F} {e : F →ₐ[ℚ] ℂ}
  {V : Idx → Family F} {v : Idx → ℝ}

open Global366.Twelve

omit [IsGalois ℚ F] in
theorem confined_exact (hn : Nonrational x y) (ho : Off (arithSet a) x y)
    (ht : Confined (arithSet a) x y T) :
    GainLink.charge T - GainLink.allowance x y =
    gain (arithSet a) T - Target x y (arithSet a) := by
  have hoff (p : Nat.Primes) (hp : p ∉ arithSet a) : netAt T p = 0 := by
    have hx : p.val ∉ primes a (a-1) := fun hh => hp (mem_subtype.mpr hh)
    simp only [primes,mem_insert,mem_union,not_or] at hx
    have pp := p.prop.two_le
    have h5 : 5 ≤ p.val := by
      have h4 : p.val ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ p.prop)
      omega
    apply sum_eq_zero
    intro v _
    rw [show net (T p v) = 0 from le_antisymm
      ((zero_ceiling (ht.1.1 p v) (Or.inl (ht.2 p hp v).1)).trans_eq (Cprime_tail h5))
      (ht.2 p hp v).2,mul_zero]
  have hs : HasSum (fun p => sourceGain T p - sourceCost T p) (Global366.score T) :=
    (gain_summable hn ht.1).hasSum.sub (cost_sum ht.1)
  have hz : HasSum (netAt T) (Global366.score T + Profile366.contact/2) := by
    simpa only [net_eq] using hs.add (allContact.div_const 2)
  have eq : Global366.score T+Profile366.contact/2 = gain (arithSet a) T :=
    hz.unique (hasSum_sum_of_ne_finset_zero hoff)
  rw [GainLink.charge,GainLink.allowance,hs.tsum_eq,Rsource_eq,height_eq _ ho,Target]
  linarith only [eq]

omit [IsGalois ℚ F] in
theorem lifted_gap (ha : 2^60 ≤ a) (hr : RootList a (a-1) R)
    (hL : Lifts (orient a (a-1)) M R e Z U) (ht : allowed (arithSet a) Z U V) :
    gapSum Z U V / 24 ≤ max 0 (majorant a) := by
  have ap : 0 < a := by omega
  have bp : 0 < a-1 := by omega
  have adj : a+1=a-1 ∨ a-1+1=a := .inr (by omega)
  have he (z : ℂ) : Read366.evalInt z (coverPoly (orient a (a-1))) = ∏ i, (z-e (U i)) := by
    simp only [hL.2.2,hr.poly]
  have hout (p : Nat.Primes) (hp : p ∉ support a (a-1)) : Outside Idx (coverPoly (orient a (a-1))) p := by
    have hx : p.val ∉ primes a (a-1) := fun hh => hp (mem_subtype.mpr hh)
    simp only [primes,mem_insert,mem_union,not_or] at hx
    have pp := p.prop.two_le
    have z {r : ℕ} (hr : 0<r) (hf : p.val ∉ r.primeFactors) : r.factorization p.val=0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hh => hf (Nat.mem_primeFactors.mpr ⟨p.prop,hh,hr.ne'⟩))
    obtain ⟨h1,h2'⟩ := orientation p ap bp adj
    rw [z ap hx.2.2.1,Nat.cast_zero] at h1
    rw [z bp hx.2.2.2,Nat.cast_zero] at h2'
    exact unweighted (by omega) h1 h2' rfl
  have ho (i : Idx) : Off (support a (a-1)) (lhsMark U i) (rhsMark Z U i) :=
    fun p hp v => off_list e _ U he Z (lifts_zeta hL) p v (hout p hp) i
  have bound (i : Idx) (_ : i ∈ (univ : Finset Idx)) :
      stableGap (lhsMark U i) (rhsMark Z U i) (V i) ≤ max 0 (majorant a) := by
    have hui : FullPoly ((-(a:ℤ):ℤ):F) (U i) = 0 := by
      have h := he (e (U i))
      rw [evalCover, prod_eq_zero (mem_univ i) (sub_self _),
        show orient a (a-1) = -(a:ℤ) from ite_eq_right (by omega)] at h
      apply e.injective
      simpa [FullPoly,map_ofNat] using h
    have hn := nr_lifts hr hL i
    unfold stableGap
    split
    · rw [confined_exact hn (ho i) (ht i)]
      exact (finite_error ha (lifts_zeta hL) hui hn (ho i) (fun p _ v => (ht i).1.1 p v)).le.trans
        (le_max_right _ _)
    · exact le_max_left _ _
  have h := sum_le_sum bound
  rw [sum_const,card_univ,cardIdx,nsmul_eq_mul] at h
  unfold gapSum
  push_cast at h
  linarith only [h]
#check lifted_gap

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms confined_exact
#print axioms lifted_gap
