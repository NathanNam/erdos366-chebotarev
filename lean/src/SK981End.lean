import SK944End
import OAI.NumberTheory.Beal.Profile.Hinge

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {K D : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype D]
    {κ : ℝ} {L : ScaledModel v κ} (I : Sector)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 18500000
set_option maxRecDepth 62000


theorem powers981 [WindowLaws L] [Bose]
    (H : ℝ) (w : D → ℝ) (hw : ∀ i, 0 < w i)
    (u : D → L.I → L.B)
    (hu : ∀ i, ∀ᶠ m in L.u, (L.lab m).av (u i m) = exp (-(w i/L.b m)))
    (x : D → ∀ j, X j → L.B) (y : D → ∀ j, X j → L.R j)
    (hx : ∀ i, ∀ᶠ j in L.U, (A j).Typed I (x i j) ∧
      ∀ s, x i j s ∈ (L.lab j.1).S j.2 ∧ L.red j (x i j s) = y i j s) :
    (demand944 (Cut.full I) A y (fun i r => max 0 (H - w i/r))).Realizes
      (fun j => ∑ i, (Leg.power (L.series.lab j) (fun s => u i j.1 * x i j s)).atSite (up H)) := by
  unfold demand944
  refine Read.realizes_finset_sup (b:=fun i j =>
    (Leg.power (L.series.lab j) (fun s => u i j.1 * x i j s)).atSite (up H)) fun i _ => ?_
  have hy : ∀ᶠ j in L.U, (A j).Typed I (y i j) := by
    filter_upwards [hx i] with j hj
    intro s t h
    rw [← (hj.2 s).2,← (hj.2 t).2,hj.1 h]
  have h : ∀ᶠ j in L.U, y i j = fun s => L.red j (x i j s) :=
    (hx i).mono fun _ hj => funext fun s => (hj.2 s).2.symm
  rw [view_full]
  erw [Probe.read_congr hy h (L.win I .id 0 (fun r => max 0 (H - w i/r)))]
  exact L.realizes_hinge (I:=I) (x:=x i) (A:=A) (hw i) (hu i) ((hx i).mono fun _ hj => ⟨hj.1,fun s => (hj.2 s).1⟩)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.powers981
