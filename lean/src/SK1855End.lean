import SK1854End
import SK1853End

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

def Unit1855 (G : ℕ) (V : ℝ) {N : ℕ} (m : Fin N → L → Section1817 E) (i : Fin N)
    (p : ℕ) (R : List (Entry L E)) : Prop :=
  Valid1852 G m i p R ∧ log p ≤ V ∧ Generators (fun l => (m i l).toMultiplier) V

theorem level1855 (p : ℕ) (q : Block B s → ℕ)
    (hp : p.Prime) (near : ∀ b, near1852 B s b (q b))
    (hl : 1 ≤ log G) (big : B.C + 2 + Erdos366.RunFactors.budget E ≤ (log G)^8) :
    ∃ m : Steps B s → L → Section1817 E,
      (∀ l, ∃ z : ℤ, z ≠ 0 ∧ (∏ d, ((m d l).value : E)) = (z:E)) ∧
      ∀ (a : Fin G) (j : Fin (G^2)) (t : Fin (lengthOf B) → ℝ),
        Closing G (top k (log G)) p (translated B s a j t (index B s none)) →
        ∀ d, Unit1855 G (top k (log G)) m d (prime B s p q d) (translated B s a j t d) := by
  have : Fact p.Prime := ⟨hp⟩
  choose runs prod norm useRun using fun b => block1852 B s b (near b)
  let c := fun _ : L => ordinary1818 (Erdos366.RunFactors.rational E p hp.pos)
  have last (l : L) : ((c l).value : E) = (p:E) := by
    change ((p : 𝓞 E) : E) = _
    rw [RingOfIntegers.coe_eq_algebraMap,map_natCast]
  let m := insert1854 B s c runs
  refine ⟨m,product1854 B s c runs p q last prod,?_⟩
  intro a j t finish d
  rcases either1851 B s d with rfl | ⟨b,i,rfl⟩
  · rw [prime_last]
    obtain ⟨_,sp,⟨v⟩,hv,full,tiles⟩ := finish
    have slot := Erdos366.RunFactors.finish_slot v sp full tiles hv
    have eq : m (index B s none) = c := last1854 _ _ _ _
    refine ⟨ending1853 _ _ eq slot,hv,?_⟩
    rw [eq]
    exact slot.2.2.1
  · have eq : prime B s p q (slot1851 B s b i) = q b := prime_one _ _ _ _ _
    rw [eq]
    have hbound : log (q b) ≤ top k (log G) :=
      (le_add_of_nonneg_right (Erdos366.RunFactors.budget_nonneg E)).trans
        (prime_size B s b hl big (near b).2.2.2)
    refine ⟨splice1853 B s b m (runs b) (some1854 B s c runs b) i _ _ (useRun b a j t i),
      hbound,?_⟩
    intro l σ
    unfold m
    rw [some1854]
    exact (norm b i l σ).trans (exp_le_exp.mpr hbound)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Unit1855
#print axioms Erdos366.Skeleton.Neutral.level1855
