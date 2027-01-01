import SK1680End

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


open Finset Erdos366.BatchGate
omit [IsGalois ℚ E]
variable {N : ℕ} {A : Type} (q : Fin (G^2) → Fin N → ℕ)
set_option maxHeartbeats 1300000

abbrev sources1686 (K : Type) [Field K] [NumberField K] :=
  Σ j : Fin (G^2), Σ i : Fin N, PPlace K (q j i)

def slot1686 (x : sources1686 q E) : residueSlots1672 E (aux1680 q) :=
  ⟨⟨q x.1 x.2.1,mem_image.mpr ⟨(x.1,x.2.1),mem_univ _,rfl⟩⟩,x.2.2⟩

theorem bijective1686 (hq : Function.Injective (fun i : Fin (G^2) × Fin N => q i.1 i.2)) :
    Function.Bijective (slot1686 (E := E) q) := by
  constructor
  · rintro ⟨j,i,w⟩ ⟨k,l,u⟩ he
    have h : (j,i) = (k,l) :=
      hq (congrArg (fun x : residueSlots1672 E (aux1680 q) => x.1.val) he)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have hw : w = u :=
      Subtype.ext (congrArg (fun x : residueSlots1672 E (aux1680 q) => x.2.val) he)
    subst u
    rfl
  · rintro ⟨⟨t,ht⟩,w⟩
    obtain ⟨⟨j,i⟩,_,rfl⟩ := mem_image.mp ht
    exact ⟨⟨j,i,w⟩,rfl⟩

def reindex1686 (K : Type) [Field K] [NumberField K]
    (hq : Function.Injective (fun i : Fin (G^2) × Fin N => q i.1 i.2)) :
    sources1686 q K ≃ residueSlots1672 K (aux1680 q) :=
  Equiv.ofBijective _ (bijective1686 q hq)

theorem place1686 (hq : Function.Injective (fun i : Fin (G^2) × Fin N => q i.1 i.2))
    (x : sources1686 q E) : (reindex1686 q E hq x).2.val = x.2.2.val := rfl

theorem aggregate1686 (hq : Function.Injective (fun i : Fin (G^2) × Fin N => q i.1 i.2))
    (f : ∀ j, ∀ i, PPlace E (q j i) → A → ℝ) :
    ∃ g : residueSlots1672 E (aux1680 q) → A → ℝ,
      (∀ j i w, g (reindex1686 q E hq ⟨j,i,w⟩) = f j i w) ∧
      (∀ x, ∃ j i, ∃ w : PPlace E (q j i), x.2.val = w.val ∧ g x = f j i w) ∧
      ∀ a D, (∑ x, g x a / D * Real.log (Nat.card (rf186 x.2.val))) =
        ∑ j, ∑ i, ∑ w : PPlace E (q j i), f j i w a / D * Real.log (Nat.card (rf186 w.val)) := by
  let e := reindex1686 q E hq
  let g := fun x => f (e.symm x).1 (e.symm x).2.1 (e.symm x).2.2
  have hg (x : sources1686 q E) : g (e x) = f x.1 x.2.1 x.2.2 := by
    unfold g
    rw [e.symm_apply_apply]
  refine ⟨g,fun j i w => hg ⟨j,i,w⟩,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    exact ⟨y.1,y.2.1,y.2.2,place1686 q hq y,hg y⟩
  · intro a D
    rw [← e.sum_comp]
    simp only [hg]
    change (∑ x : Σ j : Fin (G^2), Σ i : Fin N, PPlace E (q j i),
      f x.1 x.2.1 x.2.2 a / D * Real.log (Nat.card (rf186 x.2.2.val))) = _
    simp only [Fintype.sum_sigma]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sources1686
#print axioms Erdos366.Skeleton.Neutral.slot1686
#print axioms Erdos366.Skeleton.Neutral.bijective1686
#print axioms Erdos366.Skeleton.Neutral.reindex1686
#print axioms Erdos366.Skeleton.Neutral.place1686
#print axioms Erdos366.Skeleton.Neutral.aggregate1686
