import SixGain
import SixLines
import DegreeSides

/-! An exact decomposition on the rational primes dividing 6a(a-1).
The residual is nonnegative outside a fixed set of seven primes.
All definitions use fitted tests, without multiplicity restrictions. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

open Real
variable {a b : ℕ} {Z u x y : E} {T : Family E}

def arithSet (a : ℕ) : Finset Nat.Primes := (primes a (a-1)).subtype Nat.Prime

def partAt (n : ℤ) (x y : E) (p : Nat.Primes) :=
  ∑ f ∈ shortList.filter (fun f => f.form = n), detAt f x y p

def residual (x y : E) (T : Family E) (p : Nat.Primes) :=
  Cprime p + 0.41021 * partAt 1 x y p + 0.19961 * partAt 3 x y p - netAt T p

theorem residual_nonneg (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : admissible (arithSet a) (1-u) (Z-Z^2*u) T)
    (hp : p ∈ arithSet a) (he : p.val ∉ sevenExceptions) :
    0 ≤ residual (1-u) (Z-Z^2*u) T p := by
  let x := 1-u
  let y := Z-Z^2*u
  have h := prime_mixed hn ht (short_covers ht) hp
  have hp' : p.val ∈ primes a (a-1) := Finset.mem_subtype.mp hp
  have eq : (∑ f ∈ shortList, rate f * detAt f x y p) =
      0.41021 * partAt 1 x y p + 0.19961 * partAt 3 x y p := by
    unfold partAt
    rw [mul_sum,mul_sum,sum_filter,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro f hf
    rcases shortFlag _ (shortList_low f hf) with h1|h3|h7
    · simp [rate,h1]
    · simp [rate,h3]
    · have hd : detAt f x y p = 0 := seven_absent (by omega) hp' hz hu hn h7 he
      simp [hd]
  rw [residual,add_assoc]
  exact sub_nonneg.mpr (h.trans_eq (congrArg (Cprime p + ·) eq))

theorem residual_away (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (hd : ¬ p.val ∣ a) (hp : 5 ≤ p.val) (T : Family E) :
    residual (1-u) (Z-Z^2*u) T p = -netAt T p := by
  have hp' : p.val ∉ primes a a := by
    have h : p.val ∉ a.primeFactors := fun h => hd (Nat.mem_primeFactors.mp h).2.1
    simp only [primes,mem_insert,mem_union,not_or]
    exact ⟨by omega,by omega,h,h⟩
  have z {n : ℤ} (hr : n = 1 ∨ n = 3) : partAt n (1-u) (Z-Z^2*u) p = 0 := by
    apply sum_eq_zero
    intro f hf
    obtain ⟨h1,h2⟩ := mem_filter.mp hf
    apply le_antisymm _ (detAt_nonneg hn f p)
    apply le_trans _ (cover_finite hz hu p)
    apply sum_le_sum
    intro v _
    have h : v.val.abv ((f.i:E)*(Z-Z^2*u)-f.j*(1-u)) = 1 :=
      six_unit ha hz hu hp' v f h1 (h2.symm ▸ hr)
    rw [h,log_one,sub_zero]
  simp only [residual,Cprime_tail hp,z (Or.inl rfl : (1:ℤ)=1 ∨ (1:ℤ)=3),
    z (Or.inr rfl : (3:ℤ)=1 ∨ (3:ℤ)=3),mul_zero,add_zero,zero_sub]

def required (a : ℕ) (x y : E) :=
  let h := projective x y
  let d := triangleLoss a x y
  Profile366.contact + 0.41021*(3*(h-log 3/4-d)) + 0.19961*(3*(h+log 3/4-d)) -
    relaxedTarget a x y (arithSet a)

theorem residual_sum (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (T : Family E) :
    let x := 1-u
    let y := Z-Z^2*u
    (∑ p ∈ arithSet a, residual x y T p) =
      required a x y + relaxedTarget a x y (arithSet a) - gain (arithSet a) T := by
  have hc : (∑ p ∈ arithSet a, Cprime p) = Profile366.contact := by
    rw [← allContact.tsum_eq]
    symm
    apply tsum_eq_sum
    intro p hp
    have hm := mt (Finset.mem_subtype (p:=Nat.Prime) (s:=primes a (a-1)) (a:=p)).mpr hp
    simp only [primes,mem_insert,not_or] at hm
    have h := p.prop.two_le
    have h4 : p.val ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ p.prop)
    exact Cprime_tail (by omega)
  have hs {n : ℤ} (h : n=1 ∨ n=3) :
      (∑ p ∈ arithSet a, partAt n (1-u) (Z-Z^2*u) p) =
      tripleContact n (1-u) (Z-Z^2*u) := by
    unfold partAt
    rw [sum_comm]
    exact group_eq (b:=a-1) ha hz hu hn h
  obtain ⟨h1,h3⟩ := exact_triangles ha hz hu hn
  dsimp only [residual,required]
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,hc,
    hs (Or.inl rfl : (1:ℤ)=1 ∨ (1:ℤ)=3),hs (Or.inr rfl : (3:ℤ)=1 ∨ (3:ℤ)=3),h1,h3,sub_add_cancel]
  rfl

theorem required_lb [IsGalois ℚ E] (ha : 2^60 ≤ a) (e : E →ₐ[ℚ] ℂ)
    (hk : InCoverField (-(a:ℤ)) E) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (ho : Off (arithSet a) (1-u) (Z-Z^2*u)) :
    1.25 + 0.0104*log a < required a (1-u) (Z-Z^2*u) := by
  obtain ⟨h1,h3⟩ := exact_triangles ha hz hu hn
  dsimp only [required]
  linarith only [h1,h3,independent_gap ha e hk hz hu hn ho]

end
end Global366

#print axioms Global366.residual_nonneg
#print axioms Global366.residual_away
#print axioms Global366.residual_sum
#print axioms Global366.required_lb
