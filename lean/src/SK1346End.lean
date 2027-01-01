import SK1345End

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


open Finset Asymptotic ProbeCalculus.Internal.Ctx
attribute [local instance] Cone.costs
set_option maxHeartbeats 740000
set_option maxRecDepth 12000

theorem additive1346 {X : Type} [Finite X] [Nonempty X] (A : Env X) (s t : Plane) :
    A.drift (s+t) = A.drift s + A.drift t := by
  simpa using Costs.drift_mix A 1 1 s t

theorem sum1346 (L : PriceModel) {J : Type} [Fintype J] {Y : J → Type}
    [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)] (A : ∀ j, Env (Y j)) (s : Plane) :
    (Env.pi A).drift s = ∑ j, (A j).drift s := by
  let b := fun j => Body.tap L 0 (id : Y j → Y j)
  have hb (j) : (b j).Sep := Body.sep_tap _
  have h := Costs.cost_shift (Env.pi A) (Body.sep_pi (b:=b) hb) s
  rw [Body.sum_shift,Costs.cost_pi A hb] at h
  simp only [← Body.comap_shift] at h
  rw [Costs.cost_pi (b:=fun j => (b j).shift s) A (fun j => (hb j).shift s)] at h
  simp only [fun j => Costs.cost_shift (A j) (hb j) s,sum_add_distrib] at h
  exact (add_left_cancel h).symm

variable {ι : Type} {u : Ultrafilter ι} {C : Series u}
    {X : ι → Type} [∀ k, Finite (X k)]
    {J : Type} [Fintype J] {Y : J → ι → Type} [∀ j k, Finite (Y j k)]
    [∀ j k, Nonempty (Y j k)] (B : ∀ j, Fresh1247 C X (Y j))

theorem joined1346 (s : ι → Plane) :
    drift1338 (joined1248 B) s = ∑ j, drift1338 (B j) s := by
  unfold drift1338
  rw [← Asymptotic.mk_sum]
  exact congrArg (Asymptotic.mk u) (funext fun k =>
    sum1346 (C.lab k) (fun j => (B j).env k) (s k))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.additive1346
#print axioms Erdos366.Skeleton.Neutral.sum1346
#print axioms Erdos366.Skeleton.Neutral.joined1346
