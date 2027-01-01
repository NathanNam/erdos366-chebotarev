import SK942End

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

theorem localSum943 {J : Type} [Fintype J]
    (hr : 0 < R) (h₀ : 0 < r₀) (ha : 0 ≤ a)
    (hl : ∀ i, r₀ ≤ l i) (ht : a + R * Fintype.card D / r₀ ≤ t)
    (i : D) (hu : 0 < u i) {x : W.Val L.R} (hx : W.Typed c.I x) (hy : W.At (up t) x)
    (hw : W.Has (L.view c .id 0 (rise 0 (h i) (Set.Ico (l i) (u i)))) x)
    (d : J → ℝ) (hd : ∀ j, 0 < d j) (hh : ∀ j, (h i-t)*u i ≤ d j)
    (e : J → L.I → L.B) (he : ∀ᶠ m in L.u, ∀ j,
      (L.lab m).av (e j m) ≤ exp (-(d j/L.b m)))
    (y : J → W.Val L.R) (hg : ∀ j, W.Typed c.I (y j)) (hz : ∀ j, W.At (up t) (y j)) :
    W.Has (L.view c .id 0 (supplied939 l u h w R r₀ a b i))
      (x + ∑ j, (fun k q => L.red k (e j k.1) * y j k q : W.Val L.R)) := by
  have ht' : 0 ≤ t := (add_nonneg ha (by positivity : 0 ≤ R * (Fintype.card D : ℝ) / r₀)).trans ht
  refine (local941 l u h w hr h₀ ha hl ht i hx hy hw).add (has_sum fun j _ => ?_)
  exact error942 (radial939 l u h w hr h₀ ha hl i) ht' (e j) (hd j)
    (he.mono fun _ h' => h' j) (automatic942 l u h w hr h₀ ha ht i (hd j) hu (hh j))
    (hg j) (hz j)

theorem threshold943 (h t u c : ℝ) (hc : 0 < c) :
    ∀ᶠ S : ℝ in atTop, ∀ d, c*S ≤ d → 0 < d ∧ (h-t)*u ≤ d := by
  filter_upwards [eventually_gt_atTop (max 0 ((h-t)*u)/c)] with S hs d hd
  have hh := ((div_lt_iff₀' hc).mp hs).trans_le hd
  exact ⟨lt_of_le_of_lt (le_max_left ..) hh, (le_max_right ..).trans hh.le⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.localSum943
#print axioms Erdos366.Skeleton.Neutral.threshold943
