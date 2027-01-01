import TwelvePeak
import TwelveGap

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
open Global366.Twelve OpenRange VariableScan

omit [IsGalois ℚ F] in
theorem peak_floor (h : Neighbours a b) (hr : RootList a b R)
    (hL : Lifts (orient a b) M R e Z U) :
      2/3 * Profile366.excess a b ≤ peakMean (support a b) Z U := by
  obtain ⟨ap,bp,h3,h2,adj⟩ := h
  have he (z : ℂ) : Read366.evalInt z (coverPoly (orient a b)) = ∏ i, (z-e (U i)) := by
    simp only [hL.2.2,hr.poly]
  let S : Finset Nat.Primes := (primes a b).subtype Nat.Prime
  let g := fun p => Profile366.score p (a.factorization p) (b.factorization p) (usePlan a p)
  have hin (p : Nat.Primes) (_hp : p ∈ S) : Inside Idx (coverPoly (orient a b)) p (g p.val) := by
    obtain ⟨h1,h2'⟩ := orientation p ap bp adj
    exact inside (regular atTwoComplete atThreeComplete
      (gap ap h3 _ p.prop) (gap bp h2 _ p.prop) h1 h2' _)
  have hbound := peak_average (S:=S) e Z U he (lifts_zeta hL)
    (lifts_nonreal hr hL) (fun p => g p.val) hin
  have hsum : (∑ p ∈ S, g p.val * Real.log p.val) = localSum a b (usePlan a) :=
    Finset.sum_subtype_of_mem (fun r => g r * Real.log r) (fun _ hp => prime_mem hp)
  simp only [hsum,hL.2.1,hL.2.2,hr.average] at hbound
  change 2/3 * Profile366.excess a b ≤ peakMean S Z U
  unfold Profile366.excess Profile366.mass
  unfold Profile366.mass at hbound
  linarith only [hbound]



def PeakAt (a : ℕ) (δ : ℝ) : Prop :=
  ∃ R, RootList a (a-1) R ∧ ∃ M : ℕ, M.Prime ∧
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E)
      (f : E →ₐ[ℚ] ℂ) (z : E) (u : Idx → E), Lifts (orient a (a-1)) M R f z u ∧
  peakMean (arithSet a) z u ≤ δ



variable {δ : ℝ}

theorem peak_of_safe (ha : 2^60 ≤ a) (h : Safe a δ) : PeakAt a δ := by
  obtain ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,W,hw,hg⟩ := h
  refine ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,le_trans ?_ hg⟩
  have ap : 0 < a := by omega
  have bp : 0 < a-1 := by omega
  have adj : a+1=a-1 ∨ a-1+1=a := .inr (by omega)
  have he (z : ℂ) : Read366.evalInt z (coverPoly (orient a (a-1))) = ∏ i, (z-f (u i)) := by
    simp only [hl.2.2,hr.poly]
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
  have ho (i : Idx) : Off (support a (a-1)) (lhsMark u i) (rhsMark z u i) :=
    fun p hp v => off_list f _ u he z (lifts_zeta hl) p v (hout p hp) i
  exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ =>
    peak_stable (nr_lifts hr hl i) (ho i) (hw i))) (by norm_num)

theorem peak_obstruction (ha : 2^60 ≤ a) (h : Neighbours a (a-1)) (hs : PeakAt a δ) :
    Review.tolerance a ≤ δ := by
  obtain ⟨R,hr,M,_,E,ff,nf,gf,f,z,u,hl,hg⟩ := hs
  change peakMean (support a (a-1)) z u ≤ δ at hg
  linarith only [hg,peak_floor h hr hl,sharp_floor ha h]

theorem peak_of_length (hc : LengthComparison) (ha : 2^60 ≤ a) (hδ : 0.023835 < δ) :
    PeakAt a δ := by
  have h := cert_of_length (a:=a) (b:=a-1) hc (by omega) (by omega) (.inr (by omega))
    (show 0 < δ - 0.023835 by linarith) (show (0:ℝ) ≤ 0 by norm_num)
  exact peak_of_safe ha ((safe_certificate h).mono (by linarith))

theorem peak_tail (hs : ∀ a, Beyond (2^200) a → Review.tolerance a + 2.2506 < majorant a →
    ∃ δ, PeakAt a δ ∧ δ < Review.tolerance a) (scan : Predecessors200) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  rintro ⟨m,hm,h2,h3⟩
  have hd := beyond_of_scan (cut:=2^200) scan hm h2 h3
  have ha := large_of_weight hd.1 h3 (lt_trans (by decide) hd.2.2)
  have h : Neighbours (m+1) m := ⟨Nat.succ_pos _,hm,h3,h2,.inr rfl⟩
  obtain ⟨δ,hp,hδ⟩ := hs _ hd (powerful_loss hd h2)
  exact hδ.not_ge (peak_obstruction ha.le h hp)

#check peak_floor
#check peak_tail

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms peak_floor
#print axioms PeakAt
#print axioms peak_of_safe
#print axioms peak_obstruction
#print axioms peak_of_length
#print axioms peak_tail
