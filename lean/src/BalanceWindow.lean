import SixResidual

/-! Isolate a sum of local terms and enclose its exact threshold. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

open Real
variable {a : ℕ} {Z u x y : E} {T : Family E}

def coef : ℝ := 3*(0.41021+0.19961)-4/3
def baseLine (a : ℕ) := coef*log a/24 - tail200 a

def localBalance (x y : E) (T : Family E) (p : Nat.Primes) :=
  residual x y T p - coef*heightAt x y p

def threshold (a : ℕ) (x y : E) :=
  required a x y - coef*finiteHeight (arithSet a) x y

theorem localBalance_nonneg (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : admissible (arithSet a) (1-u) (Z-Z^2*u) T)
    (hp : p ∈ arithSet a) (he : p.val ∉ sevenExceptions) :
    0 ≤ localBalance (1-u) (Z-Z^2*u) T p := by
  apply sub_nonneg.mpr
  exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num [coef] : 0 ≤ coef)
    (cover_finite hz hu p)).trans (residual_nonneg ha hz hu hn ht hp he)

theorem localBalance_eq (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (hd : ¬ p.val ∣ a) (hp : 5 ≤ p.val) (T : Family E) :
    localBalance (1-u) (Z-Z^2*u) T p = -netAt T p := by
  have hp' : p.val ∉ primes a a := by
    have h : p.val ∉ a.primeFactors := fun h => hd (Nat.mem_primeFactors.mp h).2.1
    simp only [primes,mem_insert,mem_union,not_or]
    exact ⟨by omega,by omega,h,h⟩
  have hz' : heightAt (1-u) (Z-Z^2*u) p = 0 := by
    refine le_antisymm (cover_finite hz hu p) ?_
    apply sum_nonneg
    intro v _
    have h0 : (0,1) ∈ shortLines := by decide +kernel
    let f := shortRepresentative (0,1) h0
    have hf : f ∈ shortList := mem_image.mpr ⟨⟨(0,1),h0⟩,mem_attach ..,rfl⟩
    have he : (f.i,f.j)=(0,1) := (shortLines_realized _ h0).choose_spec.1
    have eq : f.form = 1 := by
      change lineForm (f.i,f.j)=1
      rw [he]; decide
    have hu' := six_unit ha hz hu hp' v f hf (Or.inl eq)
    rw [he] at hu'
    have hu'' : v.val.abv (1-u) = 1 := by
      rw [v.val.abv.map_sub]
      simpa [detValue] using hu'
    exact mul_nonneg (Place.weight_pos v.place).le
      (Real.log_nonneg (le_max_of_le_left hu''.ge))
  rw [localBalance,residual_away ha hz hu hn hd hp,hz',mul_zero,sub_zero]

theorem balance_criterion (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (T : Family E) :
    let x := 1-u
    let y := Z-Z^2*u
    gain (arithSet a) T ≤ relaxedTarget a x y (arithSet a) ↔
      threshold a x y ≤ ∑ p ∈ arithSet a, localBalance x y T p := by
  dsimp only [localBalance,threshold]
  rw [sum_sub_distrib,← mul_sum,residual_sum ha hz hu hn T]
  have H : (∑ p ∈ arithSet a, heightAt (1-u) (Z-Z^2*u) p) =
      finiteHeight (arithSet a) (1-u) (Z-Z^2*u) := rfl
  rw [H,sub_le_sub_iff_right]
  constructor <;> intro h <;> linarith only [h]

theorem threshold_formula (a : ℕ) (ho : Off (arithSet a) x y) :
    threshold a x y = baseLine a + (Profile366.contact-Asource)/2 - 0.051 +
      coef * (log 2/4 + log 3/4) + 3*(0.19961-0.41021)*log 3/4 -
        4/3 * triangleLoss a x y := by
  dsimp only [threshold,required,relaxedTarget,Target,baseLine,triangleLoss]
  rw [height_eq _ ho]
  unfold height mass coef
  ring

theorem threshold_window [IsGalois ℚ E] (ha : 2^60 ≤ a) (e : E →ₐ[ℚ] ℂ)
    (hk : InCoverField (-(a:ℤ)) E) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (ho : Off (arithSet a) (1-u) (Z-Z^2*u)) :
    let v := threshold a (1-u) (Z-Z^2*u)
    baseLine a + 1.3485 < v ∧ v < baseLine a + 1.3555 := by
  dsimp only
  rw [threshold_formula a ho,Asource_eq]
  unfold coef Profile366.contact
  constructor <;> linarith only [triangle_lower ha hz hu hn,triangle_upper ha e hk hz hu,
    fee_lower,Spectral93.fee_sharp,Real.log_two_gt_d9,Real.log_two_lt_d9,
    Spectral93.log_three.1,Spectral93.log_three.2]

end
end Global366

#print axioms Global366.localBalance_nonneg
#print axioms Global366.localBalance_eq
#print axioms Global366.balance_criterion
#print axioms Global366.threshold_formula
#print axioms Global366.threshold_window
