import SK1689Fill
import SK1683End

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


open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.UniformStep (width)
open Finset Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
omit [IsGalois ℚ E]
variable {k e : ℕ} (B : Board L E G k e) (u : Fin (lengthOf B) → ℝ)
    {C κ : ℝ} (hc : 1 ≤ C) (cb : Caps B C) (hκ : 0 < κ)

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
    (q : Array1497Wide d p₀ t W) (α : Fin q.p.A)

theorem usedSum1689 :
    (∑ k : used1689 G t.length, deduction d (pastRows1682 d t k.val) (key1656 d p₀ t q α k.val)) =
      ∑ k, owed1683 d p₀ t q α k := by
  have eq := Finset.sum_subtype (F:=inferInstanceAs (Fintype (used1689 G t.length))) (p:=fun i : Fin (G-1) => i.val < t.length)
    (Finset.univ.filter fun i : Fin (G-1) => i.val < t.length) (fun i => by simp)
    (fun i => deduction d (pastRows1682 d t i) (key1656 d p₀ t q α i))
  refine eq.symm.trans ?_
  rw [Finset.sum_filter]
  rfl

theorem oldBill1689 (c : used1689 G t.length → ℝ) (h : ∀ i, 0 < c i) :
    let M := fun i : used1689 G t.length => pastRows1682 d t i.val
    let r := fun i : used1689 G t.length => key1656 d p₀ t q α i.val
    let J := filled1689 B (t.length+1)
    let τ := fun i : J => extraAut1577 B i.val
    let U := fun i : J => auxiliary1579 B u hc cb hκ i.val
    (∑ g : Gal(E/ℚ), ∑ i ∈ tests1569 d M r τ g,
      (height1569 (H:=J) d M r g i:ℝ) * (panel1569 d c h U i).len) =
      fills1679 B (t.length+1) + ∑ k, owed1683 d p₀ t q α k := by
  intro M r J τ U
  rw [bill1569 d M r c h τ U]
  exact (congrArg₂ (· + ·) (usedSum1689 d p₀ t q α)
    (fill1689 B u hc cb hκ (t.length+1))).trans (add_comm _ _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.usedSum1689
#print axioms Erdos366.Skeleton.Neutral.oldBill1689
