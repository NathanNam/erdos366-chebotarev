import BW78Arbitrary
namespace Erdos366.RawLetters
open Erdos366.BillGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 7500
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.Literal
open Erdos366.FiniteShadow Erdos366.MomentProof
open NumberField Module
open scoped Classical Topology
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.TapPrice Erdos366.Projection
open Erdos366.ImageGate Erdos366.SameGate
variable {β : Type}
open Erdos366.SameGate

open Erdos366.RingGate Erdos366.ShadowHeight

variable {E : Type} [Field E] [NumberField E] {Z : Type} [Fintype Z]
  {G D : ℕ} [Fintype β]


section
variable {α : Type} {u : Ultrafilter α} {T : Series u}
  {P : α → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}

/-- The product assignment means exactly the individual raw letters,
each carrying the specified type and its zero tap. -/
theorem letters_iff {A : β → Type} {tag : β → Sector} {f : ∀ i, P i → ∀ n, A n} :
    Γ.Local (fun _ => background A tag) f ∧ AtZero Γ f ↔
    ∀ n, Γ.Typed (tag n) (X := fun _ => A n) (fun i w => f i w n) ∧
          Γ.At (X := fun _ => A n) 0 (fun i w => f i w n) := by
  constructor
  · rintro ⟨lc,hz⟩ n
    refine ⟨?_,(Ctx.at_pi (X := fun j _ => A j) (x := f)).mp hz n⟩
    filter_upwards [lc] with i h
    exact fun _ _ e => h e n le_rfl
  intro h
  refine ⟨?_,(Ctx.at_pi (X := fun j _ => A j) (x := f)).mpr fun n => (h n).2⟩
  filter_upwards [eventually_all.mpr fun n => (h n).1] with i hi
  exact fun _ _ _ e n he => (hi n).mono he e

/-- Tapping each raw scalar coordinate suffices, even when the matrices
collapse distinct letters. No support or injectivity hypothesis is used. -/
theorem from_coordinates {b : ℕ} {O : Type} {L : β → Set (Fin b → O)}
    {tag : β → Sector} {f : ∀ i, P i → ∀ n, ↥(L n)}
    (h : ∀ n j, Γ.Typed (tag n) (X := fun _ => O) (fun i w => (f i w n).val j) ∧
                Γ.At (X := fun _ => O) 0 (fun i w => (f i w n).val j)) :
    Γ.Local (fun _ => background (fun n => ↥(L n)) tag) f ∧ AtZero Γ f := by
  apply letters_iff.mpr
  intro n
  constructor
  · filter_upwards [eventually_all.mpr fun j => (h n j).1] with i hi
    exact fun _ _ e => Subtype.ext (funext fun j => hi j e)
  · have full : Γ.At (X := fun _ => Fin b → O) 0 (fun i w => (f i w n).val) :=
      (Ctx.at_pi (X := fun _ _ => O)).mpr fun j => (h n j).2
    exact full.of_factors (.of_forall fun _ _ _ e => Subtype.ext e)

end

/-- Specialize Billed to the typed raw coordinates tapped at zero. -/
theorem by_coordinate (A : Sites (𝓞 E) Z (batch G)) (D : ℕ)
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (L : β → Set (Fin (batch G) → 𝓞 E)) [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
    (I : Sector) (t : Tree β Unit) (tag : β → Sector) (size : ℝ) {ok : Prop}
    (a : Billed A D M L I t tag size ok) :
  let U := background (fun n => ↥(L n)) tag
  let x := Erdos366.ImageGate.inputs M L
  let B := table A.pos A.delta (frame E)
  let F : Unit → Law (Fin (batch G) × Index E) := fun _ => coordinates B
  ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V : Env Y) (p : Path U V)
    (v : Y → Vec (Fin (batch G) × Index E)) (r : Design),
    Form I (slack G) (cap t G) F x t p v ∧ Layout I (slack G) (cap t G) F r x t p v ∧
    V.Typed (rootSector t) v ∧
    (∀ y i (σ : E →+* ℂ), ‖σ (frame E (fun j => v y (i,j)))‖ ≤ exp size) ∧
    Priced (slack G) (cap t G) x t p v ∧
    (∃ n, Fits v n ∧ ∀ y y', Erdos366.Literal.encode (Fin (batch G) × Index E) n (v y) =
      Erdos366.Literal.encode (Fin (batch G) × Index E) n (v y') → v y = v y') ∧
    (∀ {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
      [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
      (Γ : Ctx T P) (f : ∀ i, P i → Code L),
      (∀ n j, Γ.Typed (tag n) (X := fun _ => 𝓞 E) (fun i w => (f i w n).val j) ∧
              Γ.At (X := fun _ => 𝓞 E) 0 (fun i w => (f i w n).val j)) →
      UniformOver p I F r x t v Γ f D (finrank ℚ E) G ∧
      ∀ [Countable α], (∀ i, u ≠ pure i) →
        Charged A M p I r t v Γ f D ∧
        ∀ {Q : α → Type} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] {Ξ : Ctx T Q}
          {j : ∀ i, Q i → P i}, Γ.Ext Ξ j →
          Charged A M p I r t v Ξ (fun i => f i ∘ j i) D) := by
  obtain ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,sep,run,_⟩ := a
  refine ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,sep,?_⟩
  intro α u T P _ _ Γ f h
  obtain ⟨lc,hz⟩ := from_coordinates h
  have sup : Supplied Γ f (Erdos366.ImageGate.inputs M L) t :=
    supplied_from_zero hz
      (fun l (b : ↥(L l)) (ij : Fin (batch G) × Index E) =>
        (frame E).symm ((M l).mulVec b.val ij.1) ij.2) t
  obtain ⟨bill,applyAll⟩ := run Γ f lc sup
  refine ⟨bill,?_⟩
  intro _ free
  exact applyAll free (.inl hz)
end
end Erdos366.RawLetters
#check Erdos366.RawLetters.letters_iff
#print axioms Erdos366.RawLetters.letters_iff
#check Erdos366.RawLetters.from_coordinates
#print axioms Erdos366.RawLetters.from_coordinates
#check Erdos366.RawLetters.by_coordinate
#print axioms Erdos366.RawLetters.by_coordinate
