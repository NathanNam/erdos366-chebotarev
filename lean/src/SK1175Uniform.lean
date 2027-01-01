import SK1162Local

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


open Gauss Real
variable {K F : Type} [Field K] [NumberField K] [Field F]
    {e : K →+* F} {A : Gauss.System e} (Z : Zoom A)
    {v : FinPlace K} {κ : ℝ}
    (f : ∀ j, A.Ω v (κ / Z.b j) → ℝ)

theorem uniform1175
    (h : ∀ z : ∀ j, A.Ω v (κ / Z.b j), ∃ B : ℝ, ∀ᶠ j in Z.U, |f j (z j)| ≤ B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in Z.U, ∀ x, |f j x| ≤ B := by
  let clip := fun j x => min (Z.b j : ℝ) |f j x|
  let X := fun j => Set.range (clip j)
  have hb (j) : BddAbove (X j) := by
    refine ⟨Z.b j,?_⟩
    rintro r ⟨x,rfl⟩
    exact min_le_left _ _
  have hnear (j) : ∃ z, sSup (X j) - 1 < clip j z := by
    have : Nonempty (A.Ω v (κ / Z.b j)) := (A.mean _ _).nonempty
    obtain ⟨x,⟨z,rfl⟩,hx⟩ := exists_lt_of_lt_csSup (Set.range_nonempty (clip j))
       (show sSup (X j) - 1 < sSup (X j) by linarith)
    exact ⟨z,hx⟩
  choose z hz using hnear
  obtain ⟨B,hB⟩ := h z
  refine ⟨|B|+1, by positivity, ?_⟩
  filter_upwards [hB,Z.tendsto_b_real.eventually (eventually_gt_atTop (|B|+1))] with j hj hj' x
  have hu := le_csSup (hb j) (show clip j x ∈ X j from ⟨x,rfl⟩)
  have hv := (min_le_right (Z.b j : ℝ) |f j (z j)|).trans (hj.trans (le_abs_self B))
  have hw : clip j x ≤ |B| + 1 := by
    change clip j (z j) ≤ _ at hv
    linarith only [hz j,hu,hv]
  exact (min_le_iff.mp hw).resolve_left (not_le.mpr hj')

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.uniform1175
