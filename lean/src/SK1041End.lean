import SK1040End
import OAI.NumberTheory.Beal.ProbeCalculus.ReadPack
import OAI.NumberTheory.Beal.Profile.ZoomApply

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


open Finset Real Sensor Profile Asymptotic ScaledModel
attribute [local instance] Cone.costs
set_option maxHeartbeats 850000
set_option maxRecDepth 37000
variable {ι κ : Type} {u : Ultrafilter ι} {v : Ultrafilter κ} {C : ι → Series v}
    {X : ι → κ → Type} [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)]
    {A : ∀ i j, Env (X i j)} {T : ι × κ → Type}
    [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    {Γ : ProbeCalculus.Internal.Ctx (Series.pack u C) T}
    {Δ : ∀ i, ProbeCalculus.Internal.Ctx (C i) (fun j => T (i,j))}
    {p : ∀ j, T j → X j.1 j.2}

theorem slices1041 (hs : Γ.Slices Δ) (hp : Γ.Assigns (fun z => A z.1 z.2) p)
    (R : ∀ i, Read (C i) (A i)) :
    Γ.eval (Read.pack u R) p =
      Asymptotic.pack u v (fun i => (Δ i).eval (R i) (fun j => p (i,j))) := by
  let r : ∀ i, ProbeCalculus.Internal.Read (C i) (A i) := R
  change Γ.eval (ProbeCalculus.Internal.Read.pack u r) p = _
  have he := ProbeCalculus.Internal.Read.pack_eq_mk (u:=u) r
    (p := fun i => (r i).rep)
    (.of_forall fun i => (ProbeCalculus.Internal.Read.mk_rep (r i)).symm)
  rw [he, ProbeCalculus.Internal.Ctx.eval_mk hp, hs.charge]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.slices1041
