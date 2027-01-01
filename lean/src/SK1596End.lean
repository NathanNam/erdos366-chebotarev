import SK1596Embed
import SK1595End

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


open Global366.GainLink.Packet
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  {B H : ℝ} (hB : 1 ≤ B) (hH : 0 ≤ H)
set_option maxHeartbeats 1200000
set_option maxRecDepth 13500
variable (T : Type) [Fintype T] (p : Plan (blank1593 d T) G)

theorem match1596 (hB : 1 ≤ B) (hH : 0 ≤ H) (M : Rows d)
    (hm : Function.Bijective M.mulVec) (hb : boundedEntries M B)
    (h : Fin (Count d) → ℝ) (ha : Antitone h) (hh : ∀ i, 0 ≤ h i ∧ h i ≤ H) :
    ∃ (N : Rows (blank1593 d T)) (k : Fin (Count (blank1593 d T)) → ℝ),
      Function.Bijective N.mulVec ∧ boundedEntries N B ∧ Antitone k ∧
      (∀ i, 0 ≤ k i ∧ k i ≤ H) ∧
      discrepancy (blank1593 d T) (XZ (blank1593 d T) p) sys p₀ pr N k =
        discrepancy d (XZ d (retain1595 d T p)) sys p₀ pr M h := by
  obtain ⟨N,k,hn,hb',ha',hh',h⟩ := full1596 (blank1593 d T) (letters1595 d T)
    (inject1595 d T) p sys p₀ pr hB hH M hm hb h ha hh
  refine ⟨N,k,hn,hb',ha',hh',h.trans ?_⟩
  rw [retained1595]
  unfold discrepancy prediction
  simp only [factors1595, marks1595, deduction242]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.match1596
