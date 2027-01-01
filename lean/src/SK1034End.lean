import SK1033End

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
    {T : ι → Type}
    [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    {Γ : ProbeCalculus.Internal.Ctx C T}
    {J V F : Type} [Finite J] [Finite V] [Nonempty V] (g : J → V → F) (p : ∀ i, T i → V)
set_option maxHeartbeats 10200000
set_option maxRecDepth 47000

abbrev letters1034 := Set.range (fun z => fun k => g k z)

def assignment1034 (z : V) : letters1034 g := ⟨fun k => g k z,z,rfl⟩

omit [Finite V] [Nonempty V] in
theorem local1034 (I : Sector)
    (hg : ∀ k, Γ.Typed I (fun i z => g k (p i z))) :
    Γ.Local (fun _ => Env.atom I (letters1034 g))
      (fun i z => assignment1034 g (p i z)) := by
  unfold ProbeCalculus.Internal.Ctx.Typed at hg
  filter_upwards [eventually_all.mpr hg] with i hi
  rw [Env.local_atom]
  exact fun _ _ h => Subtype.ext (funext fun k => hi k h)

omit [Finite V] [Nonempty V] in
theorem recover1034 (a : J → ℝ) (r : ℝ) (ha : ∀ k, r ≤ a k)
    (ht : ∀ k, Γ.At (fun _ => up (a k)) (fun j z => g k (p j z))) :
    Γ.At (fun _ => up r) (fun j z => assignment1034 g (p j z)) := by
  let f := fun (k : J) (_ : ι) (z : letters1034 g) => z.val k
  exact separate1029 (p:=fun j z => assignment1034 g (p j z)) f a r ha ht
    (.of_forall fun _ _ _ e => Subtype.ext (funext e))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.letters1034
#print axioms Erdos366.Skeleton.Neutral.assignment1034
#print axioms Erdos366.Skeleton.Neutral.local1034
#print axioms Erdos366.Skeleton.Neutral.recover1034
