import SK908End
import SK909End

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


open Finset Sensor WindowPrice Real
variable {D : Type} [Fintype D]
set_option maxHeartbeats 5800000
set_option maxRecDepth 28000

theorem untie910 {X : Type} [Finite X] (u h : X → ℝ) (hp : ∀ i, 0 < u i)
    (hh : Function.Injective h) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Function.Injective (fun i => u i * exp (h i*t)) := by
  have he (i : X) : Tendsto (fun t => u i * exp (h i*t)) (𝓝[>] (0:ℝ)) (𝓝 (u i)) := by
    have hc : Continuous (fun t => u i * exp (h i*t)) := by fun_prop
    simpa only [mul_zero,exp_zero,mul_one] using
      (hc.continuousAt (x:=0)).continuousWithinAt (s:=Set.Ioi 0) |>.tendsto
  have hf (i j : X) : ∀ᶠ t in 𝓝[>] (0:ℝ), u i * exp (h i*t) = u j * exp (h j*t) → i = j := by
    by_cases h₀ : u i = u j
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h₁ : 0 < t := ht
      rw [h₀]
      exact fun e => hh (mul_right_cancel₀ h₁.ne' (Real.exp_injective
        (mul_left_cancel₀ (hp j).ne' e)))
    filter_upwards [((he i).sub (he j)).eventually_ne (sub_ne_zero.mpr h₀)] with t ht
    exact fun e => (ht (sub_eq_zero.mpr e)).elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hf i)] with t ht
  exact fun {i j} h => ht i j h

theorem motion910 (I J : D → Band) (a b : D → ℝ) (t : ℝ)
    (hl : ∀ i, (J i).lo = lower909 (a i) (I i) t)
    (hr : ∀ i, ratio (J i) = ratio (I i) * exp ((a i + b i)*t))
    (i : D) (x : D → ℕ) :
    (J i).lo / (scale901 J x).val =
      ((I i).lo / (scale901 I x).val) * exp (slope908 a b i x * t) := by
  have hs : (scale901 J x).val = (scale901 I x).val * exp ((∑ k, (a k + b k)*(x k:ℝ))*t) := by
    simp only [scale901,hr,mul_pow,prod_mul_distrib,← Real.exp_nat_mul,← Real.exp_sum,sum_mul]
    exact congrArg (_ * ·) (congrArg exp (sum_congr rfl fun k _ => by ring))
  rw [hl,lower909,hs,slope908,sub_mul,Real.exp_sub]
  ring

theorem distinct910 (I : D → Band) (n : ℕ) :
    ∃ a b : D → ℝ, (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), let J := fun i => perturb909 (a i) (b i) (I i) t
      (∀ i, J i ≤ I i) ∧ ∀ g : Factor, Function.Injective
        (fun z : D × Simplex901 D n => (slot905 J g z.2.val z.1).lo) := by
  obtain ⟨a,b,ha,hb,hs⟩ := slopes908 D n
  refine ⟨a,b,ha,hb,?_⟩
  have ht := untie910 (fun z : D × Simplex901 D n => (I z.1).lo / (scale901 I z.2.val).val)
    _ (fun z => div_pos (I z.1).pos (scale901 I z.2.val).property) hs
  filter_upwards [ht,eventually_all.mpr fun i => (shrink909 (ha i) (hb i) (I i)).2.2] with t he hu
  intro J
  refine ⟨fun i => (hu i).1,?_⟩
  intro g x y h
  have hm := motion910 I J a b t (fun i => (hu i).2.1) (fun i => (hu i).2.2.2)
  apply he
  dsimp only at h ⊢
  rw [← hm x.1 x.2.val,← hm y.1 y.2.val]
  rw [start905,start905,mul_comm g.val,mul_comm g.val,← div_div,← div_div] at h
  exact (div_left_inj' g.property.ne').mp h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.untie910
#print axioms Erdos366.Skeleton.Neutral.motion910
#print axioms Erdos366.Skeleton.Neutral.distinct910
