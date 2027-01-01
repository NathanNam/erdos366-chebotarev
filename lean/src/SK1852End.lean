import SK1851End
import SK1850End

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

def near1852 (b : Block B s) (q : ℕ) : Prop :=
  q.Prime ∧ Split E q ∧ amount B s b ≤ log q ∧ log q ≤ amount B s b + grain G

def Valid1852 (G : ℕ) {N : ℕ} (m : Fin N → L → Section1817 E) (i : Fin N)
    (p : ℕ) (R : List (Entry L E)) : Prop :=
  ∃ v : FinPlace E, v.resPrime.val = p ∧
    (∃ sp : Split E v.resPrime.val, Erdos366.UniformStep.Placed G v.resPrime.val R ∧
      ∀ l, ready1817 sp (over v) (used R l) (m i l)) ∧
    ∀ {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {t : Tree L Unit}
      (F : Update1843 G δ tag I t), (∀ b x, Safe1842 b x → Added1837 b x (F b x)) →
      ∀ Q : ℕ → Frame G δ Unit tag I t, (∀ j : Fin N, Q (j.val+1) = F (m j) (Q j.val)) →
        Cleared1837 (m i) R v (Q i.val) ∧ Added1837 (m i) (Q i.val) (Q (i.val+1))

omit [IsGalois ℚ E] [Fintype L] in
theorem near_of1852 (b : Block B s) {q : ℕ} (h : Near B s b q) : near1852 B s b q := by
  exact ⟨h.1,h.2.1,h.2.2.2⟩

theorem block1852 (b : Block B s) {q : ℕ} (h : near1852 B s b q) :
    ∃ m : Fin e → L → Section1817 E,
      (∀ l, (∏ i, ((m i l).value : E)) =
        if l = (pairOf B s b).1 then (q:E) else 1) ∧
      (∀ i l (σ : E →+* ℂ), ‖σ ((m i l).value : E)‖ ≤ exp (log q)) ∧
      ∀ (a : Fin G) (j : Fin (G^2)) (t : Fin (lengthOf B) → ℝ) (i : Fin e),
        Valid1852 G m i q (translated B s a j t (slot1851 B s b i)) := by
  obtain ⟨hp,sp,lo,hi⟩ := h
  have : Fact q.Prime := ⟨hp⟩
  obtain ⟨m,w,hprod,size,_,ok⟩ := singleton1850 (order1851 B) sp
    (pairOf B s b).1 (pairOf B s b).2
  refine ⟨m,hprod,size,?_⟩
  intro a j t i
  let r := fun u => shift t (item B s a (b,order1851 B u))
  have low (u) : width (r u) ≤ log q := by
    unfold r
    rw [item_width]
    exact lo
  have high (u) : log q ≤ width (r u) + grain G := by
    unfold r
    rw [item_width]
    exact hi
  have act := ok r (fun _ => rfl) (fun _ => rfl) low high i
  rw [slot1851,translated,addition_one,List.map_singleton]
  exact ⟨(w i).val,(w i).property,act⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.near1852
#print axioms Erdos366.Skeleton.Neutral.Valid1852
#print axioms Erdos366.Skeleton.Neutral.near_of1852
#print axioms Erdos366.Skeleton.Neutral.block1852
