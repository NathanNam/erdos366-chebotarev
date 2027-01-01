import M4Copy
import M4Motion
import M4Lift

/-! Prices 1763–1769. Free copying throughout a convex hull, including
vanishing arrays and infinite legs. Different sites may recover the
same label using different local functions on the coordinate space. -/
namespace Erdos366.Prices.Mixing
open Erdos366.Prices.Body Erdos366.Prices.Cone
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K A D : Type} [Field K] {v : AbsoluteValue K ℝ}

/-- Only labels on the support of the array affect its recorded tensor. -/
theorem record_eq_on_support {F : A → K} {f g : A → D} (h : ∀ x, F x ≠ 0 → f x = g x) :
    record F f = record F g := by
  funext x
  by_cases hx : F x.1 = 0
  · simp [record, hx]
  · simp [record, h _ hx]

/-- Free copying on each truncation, including those that vanish. -/
theorem copy_hull [Finite A] [Finite D] (hv : IsNonarchimedean v)
    (P : Functional circleWidth v) (L : Layout Plane A) (F : A → K) (f : A → D)
    {S : Set Plane} (hs : ∀ a ∈ S, ∃ g : A → D, L.At a g ∧ ∀ x, F x ≠ 0 → f x = g x)
    {b : Plane} (hb : b ∈ convexHull ℝ S) :
    cost P L F f b = P.val L F := by
  by_cases hf : F = 0
  · have hz : record F f = 0 := by ext; simp [record, hf]
    rw [cost, P.zero.mpr hz, P.zero.mpr hf]
  have hh := (tap_convex hv P L hf f).convex_le ((P.val L F).unbotD 0)
  have hu : S ⊆ {x ∈ Set.univ | (cost P L F f x).unbotD 0 ≤ (P.val L F).unbotD 0} := by
    intro a ha
    obtain ⟨g,hg,he⟩ := hs a ha
    have eq : cost P L F f a = P.val L F := by
      rw [cost, record_eq_on_support he]
      exact copy_at hv P L F hg
    exact ⟨Set.mem_univ _, le_of_eq (congrArg (fun t : WithBot ℝ => t.unbotD 0) eq)⟩
  have hle : (cost P L F f b).unbotD 0 ≤ (P.val L F).unbotD 0 :=
    (convexHull_min hu hh hb).2
  refine le_antisymm ?_ (le_cost hv P L F f b)
  obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp (show cost P L F f b ≠ ⊥ from
    mt P.zero.mp (record_ne hf f))
  obtain ⟨s, ht⟩ := WithBot.ne_bot_iff_exists.mp (show P.val L F ≠ ⊥ from mt P.zero.mp hf)
  rw [← hr, ← ht, WithBot.unbotD_coe, WithBot.unbotD_coe] at hle
  rw [← hr, ← ht]
  exact WithBot.coe_le_coe.mpr hle

/-- The full and tapped prices agree at each cut, hence also at their suprema. -/
theorem tapValue_hull [Fintype D] (hv : IsNonarchimedean v)
    (P : Functional circleWidth v) (C : Cuts A) (F : A → K) (f : A → D)
    {S : Set Plane} (hs : ∀ a ∈ S, ∃ g : A → D, C.full.At a g ∧ ∀ x, F x ≠ 0 → f x = g x)
    {b : Plane} (hb : b ∈ convexHull ℝ S) :
    tapValue P C F f b = ordinary P C F := by
  unfold tapValue ordinary
  apply congrArg sSup
  apply congrArg Set.range
  funext n
  apply copy_hull hv P (C.lay n) (F ∘ C.inc n) (f ∘ C.inc n) _ hb
  intro a ha
  obtain ⟨g,hg,he⟩ := hs a ha
  exact ⟨g ∘ C.inc n, cut_at hg n, fun i hi => he _ hi⟩

end
end Erdos366.Prices.Mixing
