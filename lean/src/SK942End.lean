import SK941End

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
    {c : Cut} {a R r₀ b t d : ℝ} (l u h w : D → ℝ)
set_option maxHeartbeats 7000000
set_option maxRecDepth 32000

theorem error942 {f : ℝ → ℝ} (hf : Radial 0 f) (ht : 0 ≤ t)
    (x : L.I → L.B) (hd : 0 < d)
    (hx : ∀ᶠ m in L.u, (L.lab m).av (x m) ≤ exp (-(d/L.b m)))
    (hp : ∀ r : ℝ, 0 < r → f r - d/r ≤ t)
    {y : W.Val L.R} (hy : W.Typed c.I y) (hz : W.At (up t) y) :
    W.Has (L.view c .id 0 f) (fun j q => L.red j (x j.1) * y j q) :=
  read935 hf (hf.tilt hd.le) x hd hx (fun _ _ => le_max_right ..)
    (tap941 (hf.tilt hd.le) ht (fun r hr => max_le ht (hp r hr)) hy hz)

theorem automatic942 (hr : 0 < R) (h₀ : 0 < r₀) (ha : 0 ≤ a)
    (ht : a + R * Fintype.card D / r₀ ≤ t)
    (i : D) (hd : 0 < d) (hu : 0 < u i) (hh : (h i-t)*u i ≤ d) (r : ℝ) (hpos : 0 < r) :
    supplied939 l u h w R r₀ a b i r - d/r ≤ t := by
  have h₁ := tapLow941 u hr h₀ ha ht i r hpos
  have h₂ : 0 ≤ t := ((radial936 u hr h₀ ha i).le hpos).trans h₁
  have h₃ : 0 ≤ d / r := div_nonneg hd.le hpos.le
  rw [supplied939,sub_le_iff_le_add]
  refine max_le (h₁.trans (le_add_of_nonneg_right h₃)) ?_
  refine (upper938 r).trans ?_
  unfold rise
  split
  · rename_i he
    exact max_le (add_nonneg h₂ h₃) (sub_le_iff_le_add'.mp (((le_div_iff₀ hu).mpr hh).trans
      (div_le_div_of_nonneg_left hd.le hpos he.2.le)))
  exact add_nonneg h₂ h₃

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.error942
#print axioms Erdos366.Skeleton.Neutral.automatic942
