import G59Free
import G59Finite

namespace Erdos366.ConeBridge
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Gauss
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I K X : Type} [Field K] {v : AbsoluteValue K ℝ} {Z : I → Type} {F : I → Finset Plane}

abbrev Slots (F : I → Finset Plane) (i : I) := ↥(F i)

def points (F : I → Finset Plane) : ∀ i, Slots F i → Plane := fun _ j => j.val

def board (L : Layout Plane X) (Z : I → Type) (F : I → Finset Plane) :=
  L.prod (Cone.rearLayout Z (Slots F) (points F))

def decode (hne : ∀ i, (F i).Nonempty) (x : X × (∀ i, Slots F i → Z i)) : ∀ i, Z i :=
  fun i => x.2 i ⟨(hne i).choose,(hne i).choose_spec⟩

theorem unique_read (hne : ∀ i, (F i).Nonempty) (x : X × (∀ i, Slots F i → Z i))
    (d : ∀ i, Z i) (hx : ∀ i j, x.2 i j = d i) : d = decode hne x :=
  funext fun i => (hx i _).symm

variable [Fintype I] [∀ i, Fintype (Z i)]

def plain (F : I → Finset Plane) (S : (∀ i, Z i) → X → K) :=
  Body.single S (Cone.backs Z (Slots F))

theorem plain_eq (hne : ∀ i, (F i).Nonempty) (S : (∀ i, Z i) → X → K)
    (x : X × (∀ i, Slots F i → Z i)) :
    plain F S x = if x.2 = (fun i _ => decode hne x i) then S (decode hne x) x.1 else 0 := by
  unfold plain Body.single
  rw [Finset.sum_eq_single_of_mem (decode hne x) (Finset.mem_univ _)]
  · simp [Cone.backs]
  intro d _ hd
  have hn : x.2 ≠ (fun i _ => d i) :=
    fun h => hd (unique_read hne x d (fun i j => congrFun (congrFun h i) j))
  simp [Cone.backs,hn]

theorem plain_readable (hne : ∀ i, (F i).Nonempty) (S : (∀ i, Z i) → X → K)
    (L : Layout Plane X) (i : I) :
    Tap.Readable (board L Z F) (plain F S) (fun x => decode hne x i) (F i) := by
  intro b hb
  let j : Slots F i := ⟨b,hb⟩
  refine ⟨fun x => x.2 i j,fun x y h => h.2 i j rfl,?_⟩
  intro x hx
  rw [plain_eq hne] at hx
  split at hx
  · rename_i he
    exact (congrFun (congrFun he i) j).symm
  exact (hx rfl).elim

theorem attached_eq (hne : ∀ i, (F i).Nonempty) (S : (∀ i, Z i) → X → K)
    (d : ∀ i, Z i) (x : X) (y : ∀ i, Slots F i → Z i) :
    Rear.attach (Equiv.refl _) F S ((d,x),y) =
      if d = decode hne (x,y) then plain F S (x,y) else 0 := by
  rw [plain_eq hne]
  simp only [Rear.attach,Equiv.refl_apply]
  by_cases h : d = decode hne (x,y)
  · subst d
    simp [funext_iff]
  have hn : ¬ ∀ i j, y i j = d i := fun e => h (unique_read hne (x,y) d e)
  rw [ite_eq_right h]
  exact ite_eq_right hn

/-- The extra full assignment leg at a common hull point can be removed. -/
theorem erase [Fintype X] [∀ i, Nonempty (Z i)] (P : PlanePrice v)
    (L : Layout Plane X) (S : (∀ i, Z i) → X → K) (a : Plane)
    (hne : ∀ i, (F i).Nonempty) (hh : ∀ i, a ∈ convexHull ℝ (F i : Set Plane)) :
    P.val (Rear.arrange a L (∀ i, Z i) Z F) (Rear.attach (Equiv.refl _) F S) =
      P.val (board L Z F) (plain F S) := by
  refine Eq.trans ?_ (free_record P (board L Z F) (plain F S) (decode hne) a F hne hh
    (plain_readable hne S L))
  exact P.val_equiv (Equiv.prodAssoc _ _ _) (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
    (fun y => attached_eq hne S y.1.1 y.1.2 y.2)

end
end Erdos366.ConeBridge
