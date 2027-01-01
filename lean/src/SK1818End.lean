import SK1817End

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

variable {p : ℕ} [Fact p.Prime] (sp : Split E p) (v : PPlace E p)
  (s : Finset Gal(E/ℚ)) (m : Multiplier E)

def ordinary1818 (m : Multiplier E) : Section1817 E where
  toMultiplier := m
  A := Residue m
  lift := boundedDigit m

theorem usual1818 (gen : Generates v s m) :
    ready1817 sp v s (ordinary1818 m) ∧
    ∀ {n : ℕ} (L : Set (Fin n → 𝓞 E)), clear1817 sp v s (ordinary1818 m) L := by
  have dvd : m.value ∣ (p : 𝓞 E) := by
    apply Ideal.mem_span_singleton.mp
    refine (SplitDigits.kernel sp gen _).mpr (fun g _ => (coord_zero sp v g _).mp ?_)
    rw [map_natCast,ZMod.natCast_self]
  refine ⟨⟨dvd,fun a σ => digit_bound m (Fact.out : p.Prime).pos dvd a σ,
    (crt sp gen).toEquiv,?_⟩,?_⟩
  · intro a i
    change coord sp v i.val (boundedDigit m a) = crt sp gen a i
    rw [← crt_apply sp gen (boundedDigit m a) i]
    exact congrArg (fun r => crt sp gen r i) (digit_class m a)
  · intro n L x _ j g hg
    apply (coord_zero sp v g _).mpr
    exact (SplitDigits.kernel sp gen _).mp
      (Ideal.mem_span_singleton.mpr (dvd_mul_right m.value (x j))) g hg

theorem same1818 {n : ℕ} (L : Set (Fin n → 𝓞 E)) :
    combine1817 (ordinary1818 m) L = affineDigit m L := by
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ordinary1818
#print axioms Erdos366.Skeleton.Neutral.usual1818
#print axioms Erdos366.Skeleton.Neutral.same1818
