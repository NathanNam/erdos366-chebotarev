import CQ11Final
import OAI.NumberTheory.Beal.SectorTap.Box
import OAI.NumberTheory.Beal.ProbeCalculus.TensorAction
namespace Erdos366.FixedTaps
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw ProbeRequest)
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate Erdos366.SplitDigits
open Erdos366.ReturnGate Erdos366.LinearGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BillIdentity WindowPrice
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
variable {X Y : Type} {A : Env X} {I : Sector}

/-- Only the equality pattern of a tap matters. No group structure
or common bound on the target is required. -/
structure Table (E : Type) [Field E] [NumberField E] {X Y : Type}
    (A : Env X) (I : Sector) (f : X → Y) where
  label : X → 𝓞 E
  typed : A.Typed I label
  modulus : ℕ
  positive : 0 < modulus
  kernel : ∀ x y, modO modulus (label x) = modO modulus (label y) ↔ f x = f y

/-- The assignment set is finite. Choose the encoding before choosing
the place, temperature, laboratory, depth or subsequent readings. -/
theorem table_exists (E : Type) [Field E] [NumberField E] [Finite X]
    {f : X → Y} (h : A.Typed I f) : Nonempty (Table E A I f) := by
  let := Fintype.ofFinite (Set.range f)
  let e := Fintype.equivFin (Set.range f)
  let c : Set.range f → 𝓞 E := fun z => ((e z).val : 𝓞 E)
  have inj : Function.Injective c := by
    intro x y hxy
    exact e.injective (Fin.ext (Nat.cast_injective (R := 𝓞 E) hxy))
  let F : X → Set.range f := fun x => ⟨f x, x, rfl⟩
  let a := c ∘ F
  obtain ⟨m,hm,sep⟩ := ((eventually_gt_atTop 0).and
    (SectorTap.eventually_injOn_modO (Set.finite_range a))).exists
  refine ⟨a,fun _ _ he => congrArg c (Subtype.ext (h he)),m,hm,?_⟩
  intro x y
  constructor
  · intro hxy
    have k : F x = F y := inj (sep (Set.mem_range_self x) (Set.mem_range_self y) hxy)
    exact congrArg Subtype.val k
  · intro hxy
    exact congrArg (modO m) (congrArg c (Subtype.ext hxy : F x = F y))

variable {f : X → Y}

def Table.test (q : Table E A I f) (h : ℝ) : Test E A :=
  Test.tap ⟨.full I,q.label,q.typed,q.modulus⟩ h

theorem Table.taps (q : Table E A I f) (h : ℝ) : (q.test h).Taps :=
  Test.all_tap _ _ _

/-- The exact body, including after arbitrary reindexing. -/
theorem Table.body (q : Table E A I f) (P : PriceModel) (a : Plane) {Z : Type} [Finite Z]
    (j : Z → X) :
    Body.tap P a (fun z => modO q.modulus (q.label (j z))) =
      Body.tap P a (fun z => f (j z)) :=
  le_antisymm (Body.tap_mono _ _ fun _ _ h => (q.kernel _ _).mpr h)
    (Body.tap_mono _ _ fun _ _ h => (q.kernel _ _).mp h)

variable [Finite X] [Nonempty X]

/-- An upstream positive-modulus tap realizes the original observation
on the entire sector, for every laboratory, with no approximation. -/
theorem Table.realizes (q : Table E A I f) (L : ScaledModel v κ) (d : ℝ) :
    ((q.test d).read L).Realizes (fun i => Body.tap (L.series.lab i) (up d) f) := by
  let : NeZero q.modulus := ⟨q.positive.ne'⟩
  have ht : ∀ᶠ _i : L.ι in (L.U : Filter L.ι), A.Typed I (fun x => modO q.modulus (q.label x)) :=
    .of_forall fun _ => q.typed.post _
  rw [Table.test,Test.read_tap,WindowPrice.Tap.read]
  change (Read.tapMod (.full I) d q.modulus q.label : Read L.series (fun _ => A)).Realizes _
  rw [Read.tapMod_ne_zero]
  change ((Probe.mask (I := I) I 0 (up d)).read
    (fun _ x => modO q.modulus (q.label x)) : Read L.series (fun _ => A)).Realizes _
  rw [Probe.mask_self, Probe.read_tap ht]
  exact (Read.realizes_tap _ _).congr (.of_forall fun _ => q.body _ _ id)

end
end Erdos366.FixedTaps
