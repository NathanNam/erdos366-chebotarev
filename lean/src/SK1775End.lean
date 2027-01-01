import SK1775Code
import SK1773End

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


open Erdos366.FixedTaps WindowPrice
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped NumberField BigOperators
set_option maxHeartbeats 620000
set_option maxRecDepth 10000
variable {X Y V : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {A : Env X} {B : Env Y} {I : Sector} {f : X → V} {P : Plane} {D : ℝ}
omit [IsGalois ℚ E]

theorem vertical1775 (E : Type) [Field E] [NumberField E] (ht : A.Typed I f) (d₀ : ℝ) :
    coded1775 (E:=E) (A:=A) (fun _ _ _ s => Read.tap (up (s*d₀)) (fun _ => f)) 0 := by
  intro ε he
  obtain ⟨q⟩ := table_exists E ht
  refine ⟨q.test d₀,q.taps _,?_⟩
  intro v κ Z
  have eq (d : ℝ) : ((q.test d).read Z) = Read.tap (up d) (fun _ => f) := by
    let : NeZero q.modulus := ⟨q.positive.ne'⟩
    have ht' : ∀ᶠ _i : Z.ι in (Z.U : Filter Z.ι), A.Typed I
        (fun x => modO q.modulus (q.label x)) := .of_forall fun _ => q.typed.post _
    rw [Table.test,Test.read_tap,Tap.read]
    change (Read.tapMod (.full I) d q.modulus q.label : Read Z.series (fun _ => A)) = _
    rw [Read.tapMod_ne_zero]
    change ((Probe.mask (I:=I) I 0 (up d)).read
      (fun _ x => modO q.modulus (q.label x)) : Read Z.series (fun _ => A)) = _
    rw [Probe.mask_self,Probe.read_tap ht']
    apply le_antisymm <;> refine Read.le_iff.mpr ?_ <;> intro W z hz <;>
      obtain ⟨ass,tap⟩ := World.sees_tap.mp hz <;>
      refine World.sees_tap.mpr ⟨ass,tap.of_factors ?_⟩
    · exact .of_forall fun _ _ _ h => (q.kernel _ _).mpr h
    · exact .of_forall fun _ _ _ h => (q.kernel _ _).mp h
  simp only [one_mul,mul_zero,zero_add]
  rw [eq]
  refine ⟨(Read.ub_refl _).weaken ?_,?_⟩
  · simpa only [map_zero] using (Asymptotic.const_strictMono (u:=Z.U)).monotone he.le
  · intro s _
    rw [Table.test,Test.tap,Test.scale_run]
    exact (eq (s*d₀)).symm.le

theorem tilted1775 (E : Type) [Field E] [NumberField E] [Fintype V] [Nonempty V]
    (ht : A.Typed I f)
    (bd : (I.w {0,P} - I.dot 0) * Real.log (Fintype.card V) ≤ D) :
    coded1775 (E:=E) (A:=A) (fun _ _ _ s => Read.tap (s • P) (fun _ => f)) D := by
  intro ε he
  obtain ⟨U,htaps,h⟩ := sloped1773 E ht bd ε he
  refine ⟨U,htaps,?_⟩
  intro v κ Z
  exact ⟨(h Z).1.mono le_rfl bot_le,(h Z).2⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.vertical1775
#print axioms Erdos366.Skeleton.Neutral.tilted1775
