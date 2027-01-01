import SK1820End
import SK1837End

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


open Erdos366.QuotientTerm
open Erdos366.RunFactors Erdos366.DigitPrice Erdos366.BatchGate Erdos366.SplitDigits
open Erdos366.DigitLifts Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.UniformStep
open scoped NumberField
omit [IsGalois ℚ E]
variable {p : ℕ} {δ : 𝓞 E} {tag : L → Sector} {t : Tree L Unit}
  {I : Sector}

variable {e : ℕ} [Fact p.Prime] (w : Fin e ≃ PPlace E p) (g : Gal(E/ℚ))

def prior1846 (e j : ℕ) : Finset (Fin e) :=
  Finset.univ.filter (fun i => i.val < j)

def component1846 (D : Fin e → ZMod p → 𝓞 E) (i : Fin e) :=
  single1819 (row1820 p E (prior1846 e i.val)) (D i)

def Packet1846 (sp : Split E p) (D : Fin e → ZMod p → 𝓞 E) : Prop :=
  ∀ i : Fin e,
    ready1817 sp (w i) {g} (component1846 D i) ∧
    ∀ {n : ℕ} (A : Set (Fin n → 𝓞 E)),
      clear1817 sp (w i) {g} (component1846 D i) (domain1820 D (prior1846 e i.val) A) ∧
      Set.range (combine1817 (component1846 D i) (domain1820 D (prior1846 e i.val) A)) =
        domain1820 D (prior1846 e (i.val+1)) A

theorem zero1846 (e : ℕ) : prior1846 e 0 = ∅ := by
  simp [prior1846]

theorem successor1846 (i : Fin e) :
    prior1846 e (i.val+1) = insert i (prior1846 e i.val) := by
  ext j
  simp only [prior1846,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff]
  omega

theorem packet1846 (sp : Split E p) :
    ∃ D, (∀ i, D i 0 = 0) ∧ Packet1846 w g sp D := by
  obtain ⟨D,hz,h⟩ := all1820 sp w g
  refine ⟨D,hz,?_⟩
  intro i
  have step := h (prior1846 e i.val) i (by simp [prior1846])
  refine ⟨step.1,?_⟩
  intro n A
  rw [successor1846]
  have he : (fun a b : Fin e => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin e)) := Subsingleton.elim _ _
  have hp := (step.2.2 A).2.2
  rw [he] at hp
  exact ⟨(step.2.2 A).1,hp⟩

theorem alphabet1846 {m : L → Section1817 E} {q q' : Frame G δ Unit tag I t}
    (link : Added1837 m q q') (l : L) :
    (fromFrame1505 q').leaf.L l =
      Set.range (combine1817 (m l) ((fromFrame1505 q).leaf.L l)) := by
  cases link with
  | mk ds left old ns right new ch => exact ch.2.1 () l

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prior1846
#print axioms Erdos366.Skeleton.Neutral.component1846
#print axioms Erdos366.Skeleton.Neutral.Packet1846
#print axioms Erdos366.Skeleton.Neutral.zero1846
#print axioms Erdos366.Skeleton.Neutral.successor1846
#print axioms Erdos366.Skeleton.Neutral.packet1846
#print axioms Erdos366.Skeleton.Neutral.alphabet1846
