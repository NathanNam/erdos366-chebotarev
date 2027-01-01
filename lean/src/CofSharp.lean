import CofSelect
import CofMax

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open MeasureTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  {x y : F} {T : Family F} {n : ℕ} {ε τ : ℝ}
variable {a b M : ℕ} {R : Idx → ℂ} {Z : F} {U : Idx → F} {e : F →ₐ[ℚ] ℂ}
  {V : Idx → Family F} {v : Idx → ℝ}

theorem best_gap (h : Neighbours a b) (hr : RootList a b R)
    (hL : Lifts (orient a b) M R e Z U) (hmax : Best (support a b) Z U V) :
      2/3 * Profile366.excess a b ≤ gapSum Z U V / 24 := by
  obtain ⟨ap,bp,h3,h2,adj⟩ := h
  have he (z : ℂ) : Read366.evalInt z (coverPoly (orient a b)) = ∏ i, (z-e (U i)) := by
    simp only [hL.2.2,hr.poly]
  let S : Finset Nat.Primes := (primes a b).subtype Nat.Prime
  have mem (p : Nat.Primes) : p ∈ S ↔ p.val ∈ primes a b := Finset.mem_subtype
  let g := fun p => Profile366.score p (a.factorization p) (b.factorization p) (usePlan a p)
  have hin (p : Nat.Primes) (_hp : p ∈ S) : Inside Idx (coverPoly (orient a b)) p (g p.val) := by
    obtain ⟨h1,h2'⟩ := orientation p ap bp adj
    exact inside (regular atTwoComplete atThreeComplete
      (gap ap h3 _ p.prop) (gap bp h2 _ p.prop) h1 h2' _)
  have hout (p : Nat.Primes) (hp : p ∉ S) : Outside Idx (coverPoly (orient a b)) p := by
    have hx := mt (mem p).mpr hp
    simp only [primes,mem_insert,mem_union,not_or] at hx
    have pp := p.prop.two_le
    have z {r : ℕ} (hr : 0<r) (hf : p.val ∉ r.primeFactors) : r.factorization p.val=0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hh => hf (Nat.mem_primeFactors.mpr ⟨p.prop,hh,hr.ne'⟩))
    obtain ⟨h1,h2'⟩ := orientation p ap bp adj
    rw [z ap hx.2.2.1,Nat.cast_zero] at h1
    rw [z bp hx.2.2.2,Nat.cast_zero] at h2'
    exact unweighted (by omega) h1 h2' rfl
  have hbound := max_average (S:=S) e Z U he (lifts_zeta hL)
    (lifts_nonreal hr hL) (fun p => g p.val) hin hout hmax
  have hsum : (∑ p ∈ S, g p.val * Real.log p.val) = localSum a b (usePlan a) :=
    Finset.sum_subtype_of_mem (fun r => g r * Real.log r) (fun _ hp => prime_mem hp)
  simp only [hsum,hL.2.1,hL.2.2,hr.average] at hbound
  unfold Profile366.excess Profile366.mass
  unfold Profile366.mass at hbound
  linarith only [hbound]


theorem selected_obstruction {P : ℝ → Prop} (ha : 2^60 ≤ a) (h : Neighbours a b)
    (hc : Selected a b ε P) :
    ∃ r, P r ∧ Review.tolerance a - (0.023835 + ε) ≤ r := by
  obtain ⟨R,hr,M,_,E,ff,nf,gf,f,z,u,hl,W,hw,n,w,v,hn,he,hb,h1,h2⟩ := hc
  have hg := best_gap h hr hl hw
  have hh := card_le_univ (active z u W)
  rw [cardIdx] at hh
  have hh' : ((active z u W).card:ℝ) ≤ 24 := by exact_mod_cast hh
  refine ⟨_,h2,?_⟩
  linarith only [hg,h1,hh',flexible_bound (nr_lifts hr hl) hw.allowed hn he hb,
    VariableScan.sharp_floor ha h]

theorem certificate_bound (ha : 2^60 ≤ a) (h : Neighbours a b)
    (hc : Certificate a b ε τ) : Review.tolerance a ≤ 0.023835 + ε + τ := by
  obtain ⟨r,hr,hl⟩ := selected_obstruction ha h hc
  linarith only [show r ≤ τ from hr,hl]

#check certificate_bound

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms best_gap
#print axioms selected_obstruction
#print axioms certificate_bound
