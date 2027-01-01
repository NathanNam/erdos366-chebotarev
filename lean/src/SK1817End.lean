import SK1810End
import CZ12Full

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


open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.RunFactors
open Erdos366.DigitPrice Erdos366.DigitLifts
open scoped NumberField
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
omit [IsGalois ℚ E]

structure Section1817 (F : Type) [Field F] [NumberField F] extends Multiplier F where
  A : Type
  [ft : Fintype A]
  [neA : Nonempty A]
  lift : A → 𝓞 F

attribute [instance] Section1817.ft Section1817.neA

variable {p : ℕ} [Fact p.Prime] (sp : Split E p) (v : PPlace E p)
  (s : Finset Gal(E/ℚ)) (m : Section1817 E)

def ready1817 : Prop :=
  m.value ∣ (p : 𝓞 E) ∧
  (∀ a (σ : E →+* ℂ), ‖σ (m.lift a)‖ ≤ fieldCost E * p) ∧
  ∃ b : m.A ≃ (↥s → ZMod p), ∀ a i, coord sp v i.val (m.lift a) = b a i

def clear1817 {n : ℕ} (L : Set (Fin n → 𝓞 E)) : Prop :=
  ∀ x ∈ L, ∀ j, ∀ g ∈ s, coord sp v g (m.value * x j) = 0

def combine1817 {n : ℕ} (L : Set (Fin n → 𝓞 E))
    (x : ↥L × (Fin n → m.A)) : Fin n → 𝓞 E :=
  fun j => m.value * x.1.val j + m.lift (x.2 j)

theorem card1817 (h : ready1817 sp v s m) :
    Real.log (Fintype.card m.A) = (s.card:ℝ) * Real.log p := by
  obtain ⟨b,_⟩ := h.2.2
  rw [Fintype.card_congr b,Fintype.card_fun,Fintype.card_coe,ZMod.card,Nat.cast_pow,Real.log_pow]

theorem decode1817 (h : ready1817 sp v s m) {n : ℕ} (L : Set (Fin n → 𝓞 E))
    (zero : clear1817 sp v s m L) :
    ∃ r : (↥s → ZMod p) → m.A, ∀ x j,
      r (fun i => coord sp v i.val (combine1817 m L x j)) = x.2 j := by
  obtain ⟨b,hb⟩ := h.2.2
  refine ⟨b.symm,fun x j => ?_⟩
  apply b.injective
  rw [Equiv.apply_symm_apply]
  funext i
  rw [combine1817,map_add,zero _ x.1.property j i.val i.property,zero_add,hb]

theorem inject1817 (h : ready1817 sp v s m) {n : ℕ} (L : Set (Fin n → 𝓞 E))
    (zero : clear1817 sp v s m L) : Function.Injective (combine1817 m L) := by
  obtain ⟨r,hr⟩ := decode1817 sp v s m h L zero
  intro x y hxy
  have d : x.2 = y.2 := by
    funext j
    rw [← hr x j,← hr y j,hxy]
  refine Prod.ext (Subtype.ext (funext fun j => ?_)) d
  apply mul_left_cancel₀ m.ne
  have eq := congrFun hxy j
  simp only [combine1817,d] at eq
  exact add_right_cancel eq

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Section1817
#print axioms Erdos366.Skeleton.Neutral.ready1817
#print axioms Erdos366.Skeleton.Neutral.clear1817
#print axioms Erdos366.Skeleton.Neutral.combine1817
#print axioms Erdos366.Skeleton.Neutral.card1817
#print axioms Erdos366.Skeleton.Neutral.decode1817
#print axioms Erdos366.Skeleton.Neutral.inject1817
