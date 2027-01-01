import SK1585Prime
import SK1579End
import SK1580End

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
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 2200000
set_option maxRecDepth 20500
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1530 d sys p₀ pr cap Z₀ C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2))
open Erdos366.BatchGate Real Erdos366.UniformStep Erdos366.Phases
open Global366.GainLink.Packet Module
open Erdos366.Columns OAI.NumberTheory.Beal.Profile
variable {κ : ℝ} (hκ : 0 < κ) (hc : 1 ≤ C) (ht : t.length+1 = G)

theorem panel1585 (hκ : 0 < κ) (hc : 1 ≤ C) (ht : t.length+1 = G)
    (hw : 2*span1518 d ≤ (G:ℝ)) (M : slots1557 G → Rows d)
    (y : slots1557 G → Fin (Count d)) :
    let a := position1580 (by omega : 0 < G)
    let v := picks1509Wide d t j ∘ a
    let R := tests1569 d M y (extraAut1577 r.B)
    let U := physical1579 d r.B r.t a v hc r.caps hκ
    let W := baseWidth1514 d pr p₀ G
    let F := W + fillers1575 r.B / (finrank ℚ E:ℝ)
    ((finrank ℚ E:ℝ) * (F-W) = ∑ b, (auxiliary1579 r.B r.t hc r.caps hκ b).len) ∧
    (∀ g, ∀ i ∈ R g, ∀ l ∈ R g, i ≠ l → Disjoint (U i : Set ℝ) (U l : Set ℝ)) ∧
    (∀ g, ∃ A : Set ℝ, IsBand A ∧ SimpleBand (r.p:ℝ) A ∧ ∀ i ∈ R g, (U i : Set ℝ) ⊆ A) := by
  have _used := ht
  intro a v R U W F
  have hpos : 0 < (finrank ℚ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have inj := r.pl.2.1.2.2.1
  rw [r.joint.1] at inj
  refine ⟨?_,separated1579 d r.B r.t M y a v hc r.caps hκ (inject1580 _) hw
    (Nat.cast_pos.mpr r.joint.2.1.pos) inj⟩
  unfold F
  rw [add_sub_cancel_left,mul_div_cancel₀ _ hpos.ne',invariant1579]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.panel1585
