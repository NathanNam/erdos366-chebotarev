import SK1852End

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

theorem splice1853 (b : Block B s)
    (M : Steps B s → L → Section1817 E) (m : Fin e → L → Section1817 E)
    (same : ∀ i, M (slot1851 B s b i) = m i)
    (i : Fin e) (p : ℕ) (R : List (Entry L E))
    (run : Valid1852 G m i p R) :
    Valid1852 G M (slot1851 B s b i) p R := by
  obtain ⟨v,hv,ok,advance⟩ := run
  refine ⟨v,hv,by rw [same]; exact ok,?_⟩
  intro δ tag I t F valid Q next
  let Q' := fun n => Q (offset1851 B s b + n)
  have go (j : Fin e) : Q' (j.val+1) = F (m j) (Q' j.val) := by
    unfold Q'
    rw [← Nat.add_assoc,← time1851 B s b j,← same j]
    exact next _
  rw [time1851,same]
  have step := advance F valid Q' go
  unfold Q' at step
  rw [← Nat.add_assoc] at step
  exact step

theorem ending1853 {N : ℕ} (M : Fin N → L → Section1817 E) (i : Fin N)
    {p : ℕ} [Fact p.Prime] {V : ℝ} {m : L → Multiplier E}
    (same : M i = fun l => ordinary1818 (m l))
    {R : List (Entry L E)} (slot : Erdos366.RunFactors.Slot G V p R m) :
    Valid1852 G M i p R := by
  have keep := slot
  obtain ⟨sp,pl,_,_,v,gen⟩ := slot
  refine ⟨v.val,v.property,?_,?_⟩
  · rw [same]
    exact placed1849 v sp pl (fun l => (usual1818 sp v _ _ (gen l)).1)
  intro δ tag I t F valid Q next
  rw [next i,same]
  exact ⟨cleared1849 _ sp v (fun l => (usual1818 sp v _ _ (gen l)).2 _),
    valid _ _ (at_safe1845 (conventional1845 keep _))⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.splice1853
#print axioms Erdos366.Skeleton.Neutral.ending1853
