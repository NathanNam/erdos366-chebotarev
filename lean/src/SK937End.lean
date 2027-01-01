import SK936End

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
variable {K D : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype D]
    {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
    {c : Cut} {a R r₀ : ℝ} (l w : D → ℝ) (M : L.I → Matrix D D L.B)
set_option maxHeartbeats 6100000
set_option maxRecDepth 30000

def transmit937 (y : D → W.Val L.R) (k : D) : W.Val L.R :=
  ∑ i : D, (fun j u => L.red j (M j.1 k i) * y i j u : W.Val L.R)

omit [Fintype D] in
theorem ofScores937 {b : ℝ} (h : ∀ᶠ m in L.u, scores700 (L.lab m).av (L.b m) b w (M m))
    (hb : b ≤ R) : ∀ᶠ m in L.u, ∀ k i,
      (L.lab m).av (M m k i) ≤ exp (-(safe936 w R k i/L.b m)) := by
  filter_upwards [h] with m hm k i
  unfold safe936
  split
  · subst k
    exact (hm.1 i).le
  rename_i e
  exact (hm.2 k i e).trans (exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_right (sub_le_sub_left hb _) (L.b_pos m).le)))

theorem ranked937 [WindowLaws L] (hi : Function.Injective l) (hr : 0 < R)
    (h₀ : 0 < r₀) (ha : 0 ≤ a) (hp : ∀ i, R < w i)
    (hw : ∀ i j, l i < l j → w i + R * ((Fintype.card D : ℝ) + 1) ≤ w j)
    (hm : ∀ᶠ m in L.u, ∀ k i,
      (L.lab m).av (M m k i) ≤ exp (-(safe936 w R k i/L.b m)))
    (y : D → W.Val L.R)
    (hy : ∀ i, W.Has (L.view c .id 0
      (fun r => max 0 (low936 l R r₀ a i r - w i/r))) (y i)) :
    ∀ k, W.Has (L.view c .id 0 (low936 l R r₀ a k)) (transmit937 M y k) := by
  intro k
  exact row935 (radial936 l hr h₀ ha k)
    (fun i => (radial936 l hr h₀ ha i).tilt (hr.trans (hp i)).le)
    (fun i m => M m k i) (safe936 w R k) (positive936 w hp hr k)
    (hm.mono fun _ h => h k) (pull936 l w hi hr hw hp k) y hy

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.transmit937
#print axioms Erdos366.Skeleton.Neutral.ofScores937
#print axioms Erdos366.Skeleton.Neutral.ranked937
