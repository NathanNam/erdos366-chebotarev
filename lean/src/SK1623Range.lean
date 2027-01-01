import SK265End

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


open scoped BigOperators
omit [IsGalois ℚ E]
set_option maxHeartbeats 950000
set_option maxRecDepth 14500

theorem top1623 {I : Type} [Fintype I] [Nonempty I] (r : Readings E I G)
    {H : ℝ} (hH : 0 < H) (hg : 2 ≤ G)
    (hb : H*(G:ℝ) + radius203 G H ≤ (G:ℝ)^6/2)
    (floor : ∀ z, r.floor z ≤ (G:ℝ)^6 + H*(G:ℝ)) :
    let B := (G:ℝ)^6/2
    let μ := fun u => 𝔼 i, depth245 r u i
    let b := radius203 G H
    (∀ u ∈ ({-B,B} : Set ℝ), μ u - b ≤ 2*(G:ℝ)^6) ∧
    μ 0 + b ≤ 2*(G:ℝ)^6 := by
  intro B μ b
  have hg' : 1 ≤ (G:ℝ) := by exact_mod_cast (show 1 ≤ G by omega)
  have hlog := Real.log_nonneg hg'
  have hb₀ : 0 ≤ b := by unfold b radius203; positivity
  have hB : B = (G:ℝ)^6/2 := rfl
  change H*(G:ℝ) + b ≤ B at hb
  have nonneg : 0 ≤ B := by unfold B; positivity
  have : Nonempty (Fin r.A) := ⟨⟨0,r.many⟩⟩
  have means (u : ℝ) : μ u ≤ (G:ℝ)^6 + H*(G:ℝ) + u :=
    Finset.expect_le Finset.univ_nonempty fun i _ => add_le_add_left (floor i.1) u
  constructor
  · intro u hu
    have le : u ≤ B := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · exact neg_le_self nonneg
      · exact le_rfl
    linarith only [means u,le,hb,hb₀,hB]
  · linarith only [means 0,nonneg,hb,hB]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.top1623
