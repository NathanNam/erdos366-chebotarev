import SK1163Power
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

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


open Finset Real LocalModel LocalModel.BoseImpl Seed ProbeCalculus Profile
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 9000000
set_option maxRecDepth 60000
variable {B A : Type} [Field B] [CharZero B] [Field A] [CharZero A] [IsAlgClosed A]
    {p : Nat.Primes} (L : LocalModel B p) (I : Sector) (σ : A →+* B)
    (P₀ : Finset Nat.Primes)

/-- Prices 8077–8079. No fixed-score convergence is used. -/
theorem vanishing1163 {J : Type} {U : Filter J} (p₀ : Nat.Primes)
    (h : ℝ) {D : ℝ} (hd : 0 < D)
    {b : J → ℝ} (hb : ∀ j, 0 < b j) (ht : Tendsto b U atTop) :
    Tendsto (fun j => boseCost h ((size995 p₀ (b j) : ℝ)*D/b j) +
      h * I.mass * entropy1163 (1/(size995 p₀ (b j) : ℝ))) U (𝓝 0) := by
  let m := fun j => (size995 p₀ (b j) : ℝ)
  have hl (j : J) : (b j)^2 ≤ m j := (bounds995 p₀ (b j)).1
  have hm : Tendsto m U atTop := by
    refine tendsto_atTop_mono' _ ?_ ht
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with j hj
    exact le_trans (by nlinarith : b j ≤ b j ^ 2) (hl j)
  have hs : Tendsto (fun j => m j * D/b j) U atTop := by
    refine tendsto_atTop_mono (fun j => ?_) (ht.atTop_mul_const hd)
    rw [le_div_iff₀ (hb j)]
    exact (by ring : b j * D * b j = b j ^ 2 * D).le.trans
      (mul_le_mul_of_nonneg_right (hl j) hd.le)
  have hq : Tendsto (fun j => 1/m j) U (𝓝 0) :=
    tendsto_const_nhds.div_atTop hm
  have hq' : Tendsto (fun j => 1-1/m j) U (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hq
  have he : Tendsto (fun j => entropy1163 (1/m j)) U (𝓝 0) := by
    simpa only [Function.comp_def,entropy1163,neg_mul,zero_mul,neg_zero,log_one,
      mul_zero,sub_zero] using
      ((Real.continuous_mul_log.continuousAt.tendsto.comp hq).neg.sub
        (Real.continuous_mul_log.continuousAt.tendsto.comp hq'))
  simpa only [Function.comp_def,m, mul_zero,zero_add] using
    ((boseCost_tendsto_atTop h).comp hs).add (he.const_mul (h * I.mass))

/-- Prices 11.6 (row 97). -/
theorem proved1163 : prices1163 := by
  intro A₁ B₁ iA cA aA iB cB P p₀ hp I₀ σ₀ T D hT hD
  refine ⟨fun b hb L₀ u hu => finite1163 L₀ I₀ σ₀ P hp hT hD hb u hu,?_⟩
  intro J U b hb ht L₀ u hu
  symm
  rw [← sub_eq_zero,← Asymptotic.mk_sub,Asymptotic.mk_eq_zero]
  have e j := finite1163 (L₀ j) I₀ σ₀ P hp hT hD (hb j) (u j) (hu j)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (vanishing1163 I₀ p₀ (2*T) hD hb ht) (fun j => (e j).1) (fun j => (e j).2)

example : prices1163 := proved1163

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.vanishing1163
#print axioms Erdos366.Skeleton.Neutral.proved1163
