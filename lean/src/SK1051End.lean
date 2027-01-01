import SK1050End
import SK696End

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


open Real Finset Sensor Profile
variable {D : Type} [Fintype D] {N : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 37000

theorem spread1051 (l : Fin (N+1) → D → ℝ) (C α : ℝ) (hl : ∀ k i, 0 < l k i) :
    ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ᶠ S : ℝ in atTop, ∀ t : ℝ, t ≤ C*S →
    ∀ δ : Fin (N+1) → D → ℝ, (∀ k i, |δ k i| ≤ α) →
      let w := coeff962 l δ (drop967 t S (S^2))
      (∀ k i, g*S ≤ w k i) ∧
      ∀ k i j, l k i < l k j → w k i + g*S ≤ w k j := by
  have ha : ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ k i, g < l k i :=
    eventually_all.mpr fun k => eventually_all.mpr fun i =>
      (gt_mem_nhds (hl k i)).filter_mono nhdsWithin_le_nhds
  have hb : ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ k i j, l k i < l k j → g < l k j - l k i := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : l k i < l k j
    · exact ((gt_mem_nhds (sub_pos.mpr h)).filter_mono nhdsWithin_le_nhds).mono
        fun _ hg _ => hg
    exact .of_forall fun _ h' => (h h').elim
  filter_upwards [ha,hb] with g hx hy
  have hu : ∀ᶠ S : ℝ in atTop, ∀ k i, g*S < l k i*S + (-α) :=
    eventually_all.mpr fun k => eventually_all.mpr fun i => linear696 (hx k i)
  have hv : ∀ᶠ S : ℝ in atTop, ∀ k i j, l k i < l k j →
      g*S < (l k j - l k i)*S + (-2*α) := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : l k i < l k j
    · exact (linear696 (c:=-2*α) (hy k i j h)).mono fun _ he _ => he
    exact .of_forall fun _ h' => (h h').elim
  filter_upwards [hu,hv,eventually_ge_atTop (0:ℝ),eventually_ge_atTop (C+1)]
    with S hu' hv' hs hc t ht δ hd w
  have hT (k : Fin (N+1)) : S ≤ drop967 t S (S^2) k := by
    refine Fin.cases ?_ (fun j => (step967 j).ge) k
    rw [first967]
    nlinarith only [ht,mul_le_mul_of_nonneg_right hc hs]
  constructor
  · intro k i
    unfold w coeff962
    linarith only [hu' k i, (abs_le.mp (hd k i)).1,
      mul_le_mul_of_nonneg_right (hT k) (hl k i).le]
  · intro k i j h
    unfold w coeff962
    linarith only [hv' k i j h,(abs_le.mp (hd k i)).2,(abs_le.mp (hd k j)).1,
      mul_le_mul_of_nonneg_right (hT k) (sub_nonneg.mpr h.le)]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.spread1051
