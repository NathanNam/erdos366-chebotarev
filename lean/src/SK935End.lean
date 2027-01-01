import SK934End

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
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
    {κ : ℝ} {L : ScaledModel v κ} [WindowLaws L] {W : World L.series}
    {c : Cut} {a d : ℝ} {f g : ℝ → ℝ}
set_option maxHeartbeats 5400000
set_option maxRecDepth 30000

theorem read935 (hf : Radial a f) (hg : Radial a g)
    (x : L.I → L.B) (hd : 0 < d)
    (hx : ∀ᶠ m in L.u, (L.lab m).av (x m) ≤ exp (-(d/L.b m)))
    (hp : ∀ r : ℝ, 0 < r → f r - d/r ≤ g r)
    {y : W.Val L.R} (hy : W.Has (L.view c .id a g) y) :
    W.Has (L.view c .id a f) (fun j u => L.red j (x j.1) * y j u) := by
  obtain ⟨z,b,hz,he⟩ := lift934 L hd x hx
  have ht : W.Has (L.view c .id a (fun r => max a (f r - d/r))) y :=
    hy.mono (view_mono (hf.tilt hd.le) hg fun r hr => max_le (hg.le hr) (hp r hr))
  have h := has_view_scale hf hz (has_view_const_mul (hf.tilt hd.le) b ht)
  refine h.congr ?_
  filter_upwards [he] with j hj
  funext u
  change z j * (b j * y j u) = _
  rw [← mul_assoc,hj]

variable {D : Type} [Fintype D]

theorem row935 (hf : Radial a f) {G : D → ℝ → ℝ} (hg : ∀ i, Radial a (G i))
    (x : D → L.I → L.B) (w : D → ℝ) (hd : ∀ i, 0 < w i)
    (hx : ∀ᶠ m in L.u, ∀ i, (L.lab m).av (x i m) ≤ exp (-(w i/L.b m)))
    (hp : ∀ i r, 0 < r → f r - w i/r ≤ G i r)
    (y : D → W.Val L.R) (hy : ∀ i, W.Has (L.view c .id a (G i)) (y i)) :
    W.Has (L.view c .id a f)
      (∑ i : D, (fun j u => L.red j (x i j.1) * y i j u : W.Val L.R)) :=
  has_sum fun i _ => read935 hf (hg i) (x i) (hd i) (hx.mono fun _ h => h i) (hp i) (hy i)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.read935
#print axioms Erdos366.Skeleton.Neutral.row935
