import SK1430End
import SK910End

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
set_option maxHeartbeats 4400000
set_option maxRecDepth 25000

theorem order1431 (u h : D → ℝ) (hp : ∀ i, 0 < u i) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j,
      u i * exp (h i*t) < u j * exp (h j*t) ↔
        u i < u j ∨ u i = u j ∧ h i < h j := by
  have he (i : D) : Tendsto (fun t => u i * exp (h i*t)) (𝓝[>] (0:ℝ)) (𝓝 (u i)) := by
    have hc : Continuous (fun t => u i * exp (h i*t)) := by fun_prop
    simpa only [mul_zero,exp_zero,mul_one] using
      (hc.continuousAt (x:=0)).continuousWithinAt (s:=Set.Ioi 0) |>.tendsto
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  rcases lt_trichotomy (u i) (u j) with hij|hij|hij
  · filter_upwards [tendsto_order.1 ((he i).sub (he j)) |>.2 0 (sub_neg.mpr hij)] with t hneg
    have hl := sub_neg.mp hneg
    exact iff_of_true hl (.inl hij)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hij,mul_lt_mul_iff_right₀ (hp j),Real.exp_lt_exp,mul_lt_mul_iff_left₀
      (show 0 < t from ht)]
    simp
  · filter_upwards [tendsto_order.1 ((he j).sub (he i)) |>.2 0 (sub_neg.mpr hij)] with t hneg
    have hl := sub_neg.mp hneg
    exact iff_of_false (not_lt_of_ge hl.le) fun h =>
      h.elim (not_lt_of_ge hij.le) fun p => hij.ne p.1.symm

theorem ends1431 (J : D → Band) (n : ℕ)
    (h : ∀ g : Factor, Function.Injective
      (fun z : D × Simplex901 D (n+1) => (slot905 J g z.2.val z.1).lo)) :
    Function.Injective (fun i => (J i).lo) ∧ Function.Injective (fun i => (J i).hi) := by
  let o : Simplex901 D (n+1) := ⟨0,by simp [degree901]⟩
  let s (i : D) : Simplex901 D (n+1) := ⟨0 + axis904 i 1,by
    rw [step904]
    simp [degree901]⟩
  constructor
  · intro i j he
    refine congrArg Prod.fst (h 1 (a₁:=(i,o)) (a₂:=(j,o)) ?_)
    dsimp only
    rw [start905,start905]
    exact congrArg (· / _) he
  · intro i j he
    refine congrArg Prod.fst (h 1 (a₁:=(i,s i)) (a₂:=(j,s j)) ?_)
    dsimp only [s]
    rw [← join905,← join905,end905,end905]
    exact congrArg (· / _) he


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.order1431
#print axioms Erdos366.Skeleton.Neutral.ends1431
