import SK940End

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


open Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
variable {K D : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype D]
    {κ : ℝ} {L : ScaledModel v κ} [WindowLaws L] {W : World L.series}
    {c : Cut} {a R r₀ b t : ℝ} (l u h w : D → ℝ)
set_option maxHeartbeats 7000000
set_option maxRecDepth 32000

theorem tap941 {f : ℝ → ℝ} (hf : Radial 0 f) (ht : 0 ≤ t)
    (hle : ∀ r, 0 < r → f r ≤ t) {x : W.Val L.R} (hx : W.Typed c.I x)
    (ha : W.At (up t) x) : W.Has (L.view c .id 0 f) x := by
  have hs : W.Has (L.view c .id t (fun _ => t)) x := by
    rw [view_const,has_tap]
    exact ⟨hx,ha⟩
  exact hs.mono (view_mono₂ hf (.const _) ht hle)

theorem tapLow941 (hr : 0 < R) (h₀ : 0 < r₀) (ha : 0 ≤ a)
    (ht : a + R * Fintype.card D / r₀ ≤ t) (i : D) (r : ℝ) (hpos : 0 < r) :
    low936 u R r₀ a i r ≤ t := by
  have hn : 0 ≤ R * (Fintype.card D : ℝ) := by positivity
  apply le_trans _ ht
  unfold low936
  split
  · exact add_le_add le_rfl ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rankBounds933 u i).2 hr.le) hpos.le).trans
      (div_le_div_of_nonneg_left hn h₀ ‹_›))
  exact add_nonneg ha (div_nonneg hn h₀.le)

theorem local941 (hr : 0 < R) (h₀ : 0 < r₀) (ha : 0 ≤ a)
    (hl : ∀ i, r₀ ≤ l i) (ht : a + R * Fintype.card D / r₀ ≤ t)
    (i : D) {x : W.Val L.R} (hx : W.Typed c.I x) (hy : W.At (up t) x)
    (hw : W.Has (L.view c .id 0 (rise 0 (h i) (Set.Ico (l i) (u i)))) x) :
    W.Has (L.view c .id 0 (supplied939 l u h w R r₀ a b i)) x := by
  have hp := h₀.trans_le (hl i)
  have ht' : 0 ≤ t := (add_nonneg ha (by positivity : 0 ≤ R * (Fintype.card D : ℝ) / r₀)).trans ht
  have hw' : Radial 0 (rise 0 (h i) (Set.Ico (l i) (u i))) := by
    apply radial_rise _ _ measurableSet_Ico
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hp)] with r e
    exact fun hh => e.not_ge hh.1
  unfold supplied939
  rw [← view_sup (radial936 u hr h₀ ha i) (radial938 hp),has_sup]
  exact ⟨tap941 (radial936 u hr h₀ ha i) ht' (tapLow941 u hr h₀ ha ht i) hx hy,
    hw.mono (view_mono (radial938 hp) hw' fun r _ => upper938 r)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tap941
#print axioms Erdos366.Skeleton.Neutral.tapLow941
#print axioms Erdos366.Skeleton.Neutral.local941
