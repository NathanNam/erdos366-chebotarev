import SK1021End
import OAI.NumberTheory.Beal.ProbeCalculus.ReadProduct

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
open ProbeCalculus.Internal.Ctx
variable {ι : Type} {u : Ultrafilter ι} {C : Series u}
    {X T : ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    {A : ∀ j, Env (X j)} {Γ : ProbeCalculus.Internal.Ctx C T} {p : ∀ j, T j → X j}
set_option maxHeartbeats 10200000
set_option maxRecDepth 47000

theorem ambient1022 {Y : ι → Type} [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)]
    {B : ∀ j, Env (Y j)} (hx : Γ.Assigns A p)
    (W : Read C A) (R : Read C B)
    {Q : Read C (fun j => (A j).prod (B j))} {e : Asymptotic u}
    {q : ∀ j, Body (C.lab j) (X j × Y j)}
    (hq : Q.Realizes q) (hu : Q.UB (W.prod R) e) :
    ((Γ.prod (base C B)).more
      (fun j => (q j).comap (fun z => (p j z.1,z.2)))).price - Γ.price ≤
        Γ.eval W p + R.cost + e := by
  have hy := assigns_base C B
  have hp := hx.prod hy
  have hr : ProbeCalculus.Internal.Read.Realizes (L:=C)
      (A:=fun j => (A j).prod (B j)) Q q := hq
  have hv : ProbeCalculus.Internal.Read.UB (L:=C)
      (A:=fun j => (A j).prod (B j)) Q (W.prod R) e := hu
  have h := hv hp
  have ht : (Γ.prod (base C B)).eval (W.prod R) (ProbeCalculus.Internal.grid p (fun _ => id)) =
      Γ.eval W p + R.cost := eval_prod hx hy W R
  rw [hr hp,ht,price_prod,price_base,add_zero] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ambient1022
