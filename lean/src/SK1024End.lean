import SK1022End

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

theorem earned1024 (hx : Γ.Assigns A p) (W : Read C A)
    {Y : ι → Type} (f : ∀ j, X j → Y j) (a : Plane)
    (ha : Γ.At (fun _ => a) (fun j z => f j (p j z))) :
    Γ.eval (W ⊔ Read.tap a f : Read C A) p = Γ.eval W p := by
  let R : ProbeCalculus.Internal.Read C A := W
  have hy := hx.ext (Γ.request_ext R.rep p)
  have hf := ha.ext (Γ.request_ext R.rep p)
  have hv : ProbeCalculus.Internal.Read.Realizes (L:=C) (A:=A)
      (Read.tap a f : Read C A) (fun j => Body.tap (C.lab j) a (f j)) :=
    Read.realizes_tap a f
  change Γ.eval (R ⊔ (Read.tap a f : Read C A) : ProbeCalculus.Internal.Read C A) p = _
  rw [eval_sup hx R (Read.tap a f : Read C A),hv hy]
  simp only [Body.comap_tap,Function.comp_def]
  rw [Free.price hf,sub_self,add_zero]

theorem supplied1024 (hx : Γ.Assigns A p) {Y : ι → Type} {J : Type}
    (s : Finset J) (f : J → ∀ j, X j → Y j) (a : J → Plane)
    (ha : ∀ k ∈ s, Γ.At (fun _ => a k) (fun j z => f k j (p j z))) (W : Read C A) :
    Γ.eval ((s.sup (fun k => Read.tap (a k) (f k)) : Read C A) ⊔ W : Read C A) p = Γ.eval W p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sup_insert,sup_assoc,sup_comm (Read.tap _ _),
      earned1024 hx _ _ _ (ha k (mem_insert_self ..))]
    exact ih (fun i hi => ha i (mem_insert_of_mem hi))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.earned1024
#print axioms Erdos366.Skeleton.Neutral.supplied1024
