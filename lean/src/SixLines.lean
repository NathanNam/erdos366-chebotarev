import SixPressure
import SixSupport

/-! Exact comparison on the prime set used in the application.
These are contacts, not integrated local scores. -/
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
variable {a b : ℕ} {Z u : E}

def groupTotal (n : ℤ) (S : Finset Nat.Primes) (x y : E) :=
  ∑ f ∈ shortList.filter (fun f => f.form = n), contactSum S f x y

theorem group_eq (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    {n : ℤ} (h : n=1 ∨ n=3) :
    groupTotal n ((primes a b).subtype Nat.Prime) (1-u) (Z-Z^2*u) =
      tripleContact n (1-u) (Z-Z^2*u) := by
  apply sum_congr rfl
  intro f hf
  obtain ⟨h0,hf'⟩ := mem_filter.mp hf
  exact contact_supported ha hz hu hn f h0 (hf'.symm ▸ h)

variable [IsGalois ℚ E]

/-- Each triple uses at least 99.7 percent of its combined geometric bound. -/
theorem six_saturation (ha : 2^60 ≤ a) (e : E →ₐ[ℚ] ℂ)
    (hk : InCoverField (-(a:ℤ)) E) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u)) :
    let x := 1-u
    let y := Z-Z^2*u
    let S := (primes a b).subtype Nat.Prime
    let h := projective x y
    0.997 * (3*(h-log 3/4)) ≤ groupTotal 1 S x y ∧
      groupTotal 1 S x y ≤ 3*(h-log 3/4) ∧
    0.997 * (3*(h+log 3/4)) ≤ groupTotal 3 S x y ∧
      groupTotal 3 S x y ≤ 3*(h+log 3/4) := by
  have h60 := log_le_log (by positivity : (0:ℝ) < 2^60) (by exact_mod_cast ha : (2:ℝ)^60 ≤ a)
  rw [log_pow] at h60
  push_cast at h60
  have hlo := cover_height_strong ha e hk hz hu
  obtain ⟨h1,h3⟩ := exact_triangles ha hz hu hn
  have hl := triangle_lower ha hz hu hn
  have hh := triangle_upper ha e hk hz hu
  dsimp only
  rw [group_eq ha hz hu hn (Or.inl rfl),group_eq ha hz hu hn (Or.inr rfl)]
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [h1,h3,hl,hh,hlo,h60,Real.log_two_gt_d9,Spectral93.log_three.1,Spectral93.log_three.2]

def separate (S : Finset Nat.Primes) (x y : E) :=
  Profile366.contact + ∑ f ∈ shortList, rate f * contactSum S f x y

omit [IsGalois ℚ E] in
theorem short_covers {x y : E} {T : Family E} {S : Finset Nat.Primes}
    (ht : admissible S x y T) : Covers S T shortList := by
  intro p hp v hg
  exact shortList_mem _ (lt_of_not_ge (fun h => hg.not_ge
    (zero_ceiling (ht p hp v) (Or.inr h))))

omit [IsGalois ℚ E] in
theorem separate_bound {x y : E} {T : Family E} {S : Finset Nat.Primes}
    (hn : Nonrational x y) (ht : admissible S x y T) :
    gain S T ≤ separate S x y :=
  sum_mixed hn ht (short_covers ht)

theorem separate_gap (ha : 2^60 ≤ a) (e : E →ₐ[ℚ] ℂ)
    (hk : InCoverField (-(a:ℤ)) E) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (ho : Off ((primes a b).subtype Nat.Prime) (1-u) (Z-Z^2*u)) :
    let x := 1-u
    let y := Z-Z^2*u
    let S := (primes a b).subtype Nat.Prime
    relaxedTarget a x y S + 1.68 < separate S x y := by
  let x := 1-u
  let y := Z-Z^2*u
  let S := (primes a b).subtype Nat.Prime
  have he : 0.41021*groupTotal 1 S x y + 0.19961*groupTotal 3 S x y ≤
      ∑ f ∈ shortList, rate f * contactSum S f x y := by
    unfold groupTotal
    rw [mul_sum,mul_sum,sum_filter,sum_filter,←sum_add_distrib]
    refine sum_le_sum (fun f _ => ?_)
    have hpos : 0 ≤ contactSum S f x y :=
      sum_nonneg fun p _ => detAt_nonneg hn f p
    by_cases h : f.form = 1
    · simp [rate,h]
    by_cases h' : f.form = 3
    · simp [rate,h']
    simp only [ite_eq_right h,ite_eq_right h',add_zero]
    exact mul_nonneg (rate_pos f).le hpos
  have hd := independent_gap ha e hk hz hu hn ho
  have h60 := log_le_log (by positivity : (0:ℝ)<2^60) (by exact_mod_cast ha : (2:ℝ)^60 ≤ a)
  rw [log_pow] at h60
  push_cast at h60
  unfold x y S at he
  rw [group_eq ha hz hu hn (Or.inl rfl),group_eq ha hz hu hn (Or.inr rfl)] at he
  dsimp only [separate]
  linarith only [hd,he,h60,log_two_gt_d9]

end
end Global366

#print axioms Global366.six_saturation
#print axioms Global366.separate_bound
#print axioms Global366.separate_gap
