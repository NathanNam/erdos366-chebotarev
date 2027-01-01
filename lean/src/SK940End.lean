import SK939End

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


open Real Profile Asymptotic ScaledModel ProbeCalculus.World
variable {D : Type} [Fintype D] (u δ : D → ℝ) {R : ℝ}
set_option maxHeartbeats 7400000
set_option maxRecDepth 33000

theorem spacing940 (hu : ∀ i, 0 < u i) (R : ℝ) :
    ∀ᶠ S : ℝ in atTop, (∀ i, R < S*u i + δ i) ∧
      ∀ i j, u i < u j → S*u i + δ i + R * ((Fintype.card D : ℝ) + 1) ≤ S*u j + δ j := by
  refine Eventually.and (eventually_all.mpr fun i => ?_)
    (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
  · filter_upwards [eventually_gt_atTop ((R-δ i)/u i)] with S h
    linarith only [(div_lt_iff₀ (hu i)).mp h]
  by_cases e : u i < u j
  · filter_upwards [eventually_ge_atTop
      ((δ i + R*((Fintype.card D : ℝ) + 1) - δ j)/(u j-u i))] with S h _
    linarith only [(div_le_iff₀ (sub_pos.mpr e)).mp h]
  exact .of_forall fun _ h => (e h).elim

def request940 (u w : D → ℝ) (R r₀ a : ℝ) (G : D → ℝ → ℝ) (i : D) (r : ℝ) :=
  max (G i r) (max 0 (low936 u R r₀ a i r - w i/r))

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
    {κ : ℝ} {L : ScaledModel v κ} [WindowLaws L] {W : World L.series}
    {c : Cut} {a r₀ b : ℝ} (l h : D → ℝ)

theorem passage940 (hi : Function.Injective u) (hr : 0 < R)
    (h₀ : 0 < r₀) (hl : ∀ i, r₀ ≤ l i) (hu : ∀ i, l i < u i) :
    ∀ᶠ S : ℝ in atTop, let w := fun i => S*u i + δ i
    ∀ (a b : ℝ), 0 ≤ a →
    ∀ (M : L.I → Matrix D D L.B),
    (∀ᶠ m in L.u, ∀ k i, (L.lab m).av (M m k i) ≤ exp (-(safe936 w R k i/L.b m))) →
    ∀ G : D → ℝ → ℝ, (∀ i, Radial 0 (G i)) → (∀ i r, r₀ ≤ r → b ≤ G i r) →
    (∀ i, Radial 0 (request940 u w R r₀ a G i)) ∧
    ∀ y : D → W.Val L.R,
    (∀ i, W.Has (L.view c .id 0 (request940 u w R r₀ a G i)) (y i)) →
    ∀ k, W.Has (L.view c .id 0 (supplied939 l u h w R r₀ a b k)) (transmit937 M y k) := by
  filter_upwards [spacing940 u δ (fun i => (h₀.trans_le (hl i)).trans (hu i)) R] with S hs
  intro w a b ha M hm G hg hb
  have ht (i) : Radial 0 (request940 u w R r₀ a G i) := by
    exact (hg i).sup ((radial936 u hr h₀ ha i).tilt (hr.trans (hs.1 i)).le)
  exact ⟨ht,fun y hy => both939 l u h w hi hr h₀ ha hl hs.1 hs.2 M hm _
    ht (fun i r e => (hb i r e).trans (le_max_left ..)) (fun _ _ _ => (le_max_right ..).trans (le_max_right ..)) y hy⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.spacing940
#print axioms Erdos366.Skeleton.Neutral.request940
#print axioms Erdos366.Skeleton.Neutral.passage940
