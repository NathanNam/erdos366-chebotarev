import SK905End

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
set_option maxHeartbeats 5200000
set_option maxRecDepth 26000

def lower909 (a : ℝ) (I : Band) (u : ℝ) := I.lo * exp (a*u)
def upper909 (b : ℝ) (I : Band) (u : ℝ) := I.hi * exp (-(b*u))
def perturb909 (a b : ℝ) (I : Band) (u : ℝ) : Band :=
  if h : lower909 a I u < upper909 b I u then
    ⟨lower909 a I u,upper909 b I u,mul_pos I.pos (exp_pos _),h⟩ else I

theorem shrink909 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (I : Band) :
    Tendsto (fun u => (perturb909 a b I u).lo) (𝓝[>] 0) (𝓝 I.lo) ∧
    Tendsto (fun u => (perturb909 a b I u).hi) (𝓝[>] 0) (𝓝 I.hi) ∧
    ∀ᶠ u in 𝓝[>] (0:ℝ), perturb909 a b I u ≤ I ∧
      (perturb909 a b I u).lo = lower909 a I u ∧
      (perturb909 a b I u).hi = upper909 b I u ∧
      ratio (perturb909 a b I u) = ratio I * exp ((a+b)*u) := by
  have h : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl : Tendsto (lower909 a I) (𝓝[>] 0) (𝓝 I.lo) := by
    simpa only [mul_zero,exp_zero,mul_one] using! (((Real.continuous_exp.tendsto _).comp (h.const_mul a)).const_mul I.lo)
  have hh : Tendsto (upper909 b I) (𝓝[>] 0) (𝓝 I.hi) := by
    simpa only [mul_zero,neg_zero,exp_zero,mul_one] using! (((Real.continuous_exp.tendsto _).comp (h.const_mul b).neg).const_mul I.hi)
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ), (perturb909 a b I u).lo = lower909 a I u ∧
      (perturb909 a b I u).hi = upper909 b I u := by
    filter_upwards [(hh.sub hl).eventually (lt_mem_nhds (sub_pos.mpr I.lt))] with u hu
    simp only [perturb909,dite_eq_left (show lower909 a I u < upper909 b I u from sub_pos.mp hu),and_self]
  refine ⟨hl.congr' (he.mono fun _ h₀ => h₀.1.symm),hh.congr' (he.mono fun _ h₀ => h₀.2.symm),?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with u he hu
  have hp : 0 < u := hu
  refine ⟨?_,he.1,he.2,?_⟩
  · rw [Band.le_iff,he.1,he.2,lower909,upper909]
    exact ⟨le_mul_of_one_le_right I.pos.le (one_le_exp_iff.mpr (mul_pos ha hp).le),
      mul_le_of_le_one_right I.hi_pos.le (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hb hp).le))⟩
  rw [ratio,ratio,he.1,he.2,lower909,upper909,add_mul,exp_add,exp_neg]
  have hI := I.hi_pos
  field_simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lower909
#print axioms Erdos366.Skeleton.Neutral.upper909
#print axioms Erdos366.Skeleton.Neutral.perturb909
#print axioms Erdos366.Skeleton.Neutral.shrink909
