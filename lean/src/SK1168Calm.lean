import SK1167End
import SK196Core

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


open Gauss Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
set_option maxHeartbeats 3400000
set_option maxRecDepth 76000
variable {K A : Type} [Field K] [NumberField K] [Field A] {ι : K →+* A}
  {S : Gauss.System ι} (Q : Gauss.Zoom S) (v : FinPlace K)

/-- A single sample handles a list whose length is allowed to grow
arbitrarily with b. No independence between the listed prices is used. -/
theorem simultaneous1168 {D : ℕ → Type} [∀ n, Fintype (D n)]
    (f : ∀ n, D n → ∀ t, S.Ω v t → ℝ)
    (hb : ∀ n, 0 < n → ∀ j t, 0 < t → Mean.Bdd (f n j t))
    (hn : ∀ n, 0 < n → ∀ j t, 0 < t → ∀ s, 0 ≤ f n j t s)
    (hm : ∀ n, 0 < n → ∀ j, Tendsto (fun t => S.mean v t (f n j t)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun m => ∑ i, f (Q.b m) i (Q.t m) (Q.cold v m)) Q.U (𝓝 0) := by
  refine Q.calm_cold (v:=v) (fun n t s => ∑ i, f n i t s)
    (fun n h t ht => Mean.Bdd.sum univ (fun i => f n i t) fun i _ => hb n h i t ht)
    (fun n h t ht s => Finset.sum_nonneg fun i _ => hn n h i t ht s) ?_
  intro n h
  simp only [Mean.sum]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum univ (fun j _ => hm n h j)

/-- The constant subtraction can be different for every observation and
scale, and can be arbitrarily large. -/
theorem subtract1168 {D : ℕ → Type} [∀ n, Fintype (D n)]
    (u w : ∀ m : Q.I, D (Q.b m) → ℝ)
    (h : Tendsto (fun m => ∑ i, |u m i - w m i|) Q.U (𝓝 0))
    (c : ∀ m : Q.I, D (Q.b m) → ℝ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m in Q.U, ∀ i, |(u m i - c m i) - (w m i - c m i)| < ε := by
  filter_upwards [h.eventually (gt_mem_nhds he)] with m hm i
  rw [sub_sub_sub_cancel_right]
  exact lt_of_le_of_lt (Finset.single_le_sum
    (f:=fun j => |u m j - w m j|) (fun j _ => abs_nonneg _) (mem_univ i)) hm


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.simultaneous1168
#print axioms Erdos366.Skeleton.Neutral.subtract1168
