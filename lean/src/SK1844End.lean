import SK1820End
import CZ12Single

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


open Erdos366.RunFactors Erdos366.DigitPrice Erdos366.BatchGate Erdos366.SplitDigits
open Erdos366.DigitLifts Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.UniformStep
open scoped NumberField
omit [IsGalois ℚ E]
variable {p : ℕ} [Fact p.Prime] {β : Type}

def empty1844 (K : Type) [Field K] [NumberField K] : Section1817 K where
  toMultiplier := ⟨1,one_ne_zero⟩
  A := Unit
  lift := fun _ => 0

def at1844 (l : β) (a : Section1817 E) (i : β) : Section1817 E :=
  if i = l then a else empty1844 E

theorem empty_ready1844 (sp : Split E p) (v : PPlace E p) :
    ready1817 sp v ∅ (empty1844 E) := by
  refine ⟨one_dvd _,?_,?_⟩
  · intro a σ
    change ‖σ ((0 : 𝓞 E) : E)‖ ≤ _
    rw [RingOfIntegers.coe_eq_algebraMap,map_zero,map_zero,norm_zero]
    exact mul_nonneg (zero_le_one.trans (fieldCost_ge E)) (by positivity)
  · let _ : Unique (↥(∅ : Finset Gal(E/ℚ)) → ZMod p) := inferInstance
    refine ⟨Equiv.ofUnique Unit (↥(∅ : Finset Gal(E/ℚ)) → ZMod p),?_⟩
    exact fun a g => (Finset.notMem_empty _ g.property).elim

theorem empty_clear1844 (sp : Split E p) (v : PPlace E p) {n : ℕ} (A : Set (Fin n → 𝓞 E)) :
    clear1817 sp v ∅ (empty1844 E) A := by
  intro x hx j g hg
  exact (Finset.notMem_empty _ hg).elim

theorem blank1844 {n : ℕ} (A : Set (Fin n → 𝓞 E)) :
    Set.range (combine1817 (empty1844 E) A) = A := by
  have h (x : ↥A × (Fin n → (empty1844 E).A)) :
      combine1817 (empty1844 E) A x = x.1.val := by
    funext j
    change (1 : 𝓞 E) * x.1.val j + 0 = x.1.val j
    simp
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    rw [h]
    exact x.1.property
  · intro hy
    exact ⟨(⟨y,hy⟩,fun _ => ()),h _⟩

theorem read_single1844 (sp : Split E p) (v : PPlace E p) (r : Entry β E)
    {m : Section1817 E} (gen : ready1817 sp v {r.aut} m)
    (low : width r ≤ Real.log p) (high : Real.log p ≤ width r + grain G) :
    Placed G p [r] ∧ ∀ i, ready1817 sp v (used [r] i) (at1844 r.leaf m i) := by
  constructor
  · intro i t ht
    rw [used_single] at ht
    split at ht
    next e =>
      subst i
      have := Finset.mem_singleton.mp ht
      subst t
      exact Or.inr ⟨r,by simp [pieces],low,high⟩
    next => simp at ht
  · intro i
    rw [used_single,at1844]
    by_cases e : i = r.leaf
    · simpa only [ite_eq_left e] using gen
    · simpa only [ite_eq_right e] using empty_ready1844 sp v

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.empty1844
#print axioms Erdos366.Skeleton.Neutral.at1844
#print axioms Erdos366.Skeleton.Neutral.empty_ready1844
#print axioms Erdos366.Skeleton.Neutral.empty_clear1844
#print axioms Erdos366.Skeleton.Neutral.blank1844
#print axioms Erdos366.Skeleton.Neutral.read_single1844
