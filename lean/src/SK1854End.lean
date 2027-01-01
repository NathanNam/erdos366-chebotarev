import SK1851End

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


open Filter Real NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.RunFactors (Closing Singles Slot Frame)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns
open Erdos366.QuotientTerm Erdos366.DigitPrice Erdos366.DigitLifts
open scoped NumberField
variable {k e : ℕ} (B : Board L E G k e) (s : Fin (k+1))

omit [IsGalois ℚ E]


variable (c : L → Section1817 E) (m : Block B s → Fin e → L → Section1817 E)

def insert1854 (d : Steps B s) : L → Section1817 E :=
  match (index B s).symm d with
  | none => c
  | some (b,g) => m b ((order1851 B).symm g)

omit [Fintype L] in
theorem last1854 : insert1854 B s c m (index B s none) = c := by
  rw [insert1854,Equiv.symm_apply_apply]

omit [Fintype L] in
theorem some1854 (b : Block B s) (i : Fin e) :
    insert1854 B s c m (slot1851 B s b i) = m b i := by
  simp only [insert1854,slot1851,Equiv.symm_apply_apply]

omit [Fintype L] in
theorem product1854 (p : ℕ) (q : Block B s → ℕ)
    (last : ∀ l, ((c l).value : E) = (p:E))
    (run : ∀ b l, (∏ i, ((m b i l).value : E)) =
        if l = (pairOf B s b).1 then (q b:E) else 1) (l : L) :
    ∃ z : ℤ, z ≠ 0 ∧ (∏ d, ((insert1854 B s c m d l).value : E)) = (z:E) := by
  let z : Block B s → ℤ := fun b => if l = (pairOf B s b).1 then (q b:ℤ) else 1
  let Z : ℤ := p * ∏ b, z b
  let f := fun d => ((insert1854 B s c m d l).value : E)
  have each (b : Block B s) :
      (∏ g, f (index B s (some (b,g)))) = (z b:E) := by
    rw [← (order1851 B).prod_comp (fun g => f (index B s (some (b,g))))]
    change (∏ i, ((insert1854 B s c m (slot1851 B s b i) l).value : E)) = _
    simp only [some1854,run,z,Int.cast_ite,Int.cast_natCast,Int.cast_one]
  have eq : (∏ d, f d) = (Z:E) := by
    rw [← (index B s).prod_comp f,Fintype.prod_option,Fintype.prod_prod_type]
    have h : f (index B s none) = (p:E) := by unfold f; rw [last1854,last]
    simp only [h,each,Z,Int.cast_mul,Int.cast_prod,Int.cast_natCast]
  refine ⟨Z,?_,eq⟩
  intro hz
  have h : (∏ d, f d) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun d _ =>
      RingOfIntegers.coe_ne_zero_iff.mpr (insert1854 B s c m d l).ne
  exact h (eq.trans (by rw [hz,Int.cast_zero]))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.insert1854
#print axioms Erdos366.Skeleton.Neutral.last1854
#print axioms Erdos366.Skeleton.Neutral.some1854
#print axioms Erdos366.Skeleton.Neutral.product1854
