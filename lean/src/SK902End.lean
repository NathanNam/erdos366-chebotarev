import SK901End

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


open Erdos366.PacketCosts WindowPrice WindowPrice.Pool Finset Sensor
variable {D : Type} [Fintype D] (I : D → Band)
set_option maxHeartbeats 4300000
set_option maxRecDepth 24000

theorem majorant902 : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i, ratio (I i) ≤ r := by
  have h : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), ∀ i, ratio (I i) ≤ r :=
    eventually_all.mpr fun i => (eventually_ge_nhds (ratio_lt (I i))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,h₁,h₂⟩ := (h.and ((eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)).exists
  exact ⟨r,h₁,h₂,hr⟩

theorem bound902 (n : ℕ) {r : ℝ} (hr : 0 < r) (h : ∀ i, ratio (I i) ≤ r) :
    shellMass901 I n ≤ ((n:ℝ)+1)^Fintype.card D * r^n := by
  have he (x : Shell901 D n) : (scale901 I x.val).val ≤ r^n := by
    refine (Finset.prod_le_prod₀ (s:=univ) (f:=fun i => ratio (I i)^x.val i) (g:=fun i => r^x.val i)
      (fun i _ => (pow_pos (ratio_pos (I i)) (x.val i)).le)
      (fun i _ => pow_le_pow_left₀ (ratio_pos _).le (h i) _)).trans_eq ?_
    rw [Finset.prod_pow_eq_pow_sum]
    exact congrArg (r^·) x.property
  refine (sum_le_sum (s:=univ) fun x _ => he x).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size901 (D:=D) n) (pow_pos hr _).le

theorem vanish902 : Tendsto (shellMass901 I) atTop (𝓝 0) := by
  obtain ⟨r,hr,h₁,h⟩ := majorant902 I
  have ht := ((tendsto_pow_const_mul_const_pow_of_lt_one (Fintype.card D) hr.le h₁).comp
    (tendsto_add_atTop_nat 1)).div_const r
  simp only [Function.comp_def,Nat.cast_add,Nat.cast_one,pow_succ,mul_div_assoc,
    mul_div_cancel_right₀ _ hr.ne',zero_div] at ht
  exact squeeze_zero (fun n => sum_nonneg fun (x : Shell901 D n) _ => (scale901 I x.val).property.le)
    (fun n => bound902 I n hr h) ht

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.majorant902
#print axioms Erdos366.Skeleton.Neutral.bound902
#print axioms Erdos366.Skeleton.Neutral.vanish902
