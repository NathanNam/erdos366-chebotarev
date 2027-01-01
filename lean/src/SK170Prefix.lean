import SK170Charge
import SK170Joins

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G)
variable (Z : ScaledModel v.val a.κ₀) (M : ℕ) [NeZero M]
variable (F : JetRange (G := G) d p v M)

variable (pr : Finset Nat.Primes) (l : ℕ)

/-- The per-coordinate overlap with the prefix. Its calculation is a
separate issue from the maximum and the supply of the jets. -/
def prefixOverlap (hd : modulus pr l ∣ M) (c : Alphabet d) : Asymptotic Z.U :=
  let : NeZero (modulus pr l) := ⟨(modulusPositive _ _).ne'⟩
  (singlePort Z a.out hd ((G:ℝ)^60) ⊓ priorJets d p v a Z M F c).cap (up 0)

/-- Apply the defect maximum with the same assignment, quotient and
root for the entire reduced test. No estimate on the meet is assumed. -/
theorem priorPrefixUB (hd : modulus pr l ∣ M) (hc : markerClause d a) (hG : 0 < G)
    (htop : ∀ r : LiveRun d, d.mesh.z r.val.2.2.1 * (G:ℝ)^60 ≤
        Erdos366.Rho.top v.val.resPrime F.N F.prec F.root) :
    ((reducedPrior (XZ d a) pr l (jetLoss d * (G:ℝ)^60) ((G:ℝ)^60)).read Z).UB
      ((beforePrefixes d a).read Z)
      (∑ _α : Fin a.A, ∑ _k : Fin (batch G), ∑ c : Alphabet d,
        (Asymptotic.const Z.U (a.out.mass * (Module.finrank ℚ E : ℝ) *
          Real.log (modulus pr l) * (G:ℝ)^60) - prefixOverlap d p v a Z M F pr l hd c)) := by
  let : NeZero (modulus pr l) := ⟨(modulusPositive _ _).ne'⟩
  let B := (beforePrefixes d a).read Z
  let e := fun c => Asymptotic.const Z.U (a.out.mass * (Module.finrank ℚ E : ℝ) *
    Real.log (modulus pr l) * (G:ℝ)^60) - prefixOverlap d p v a Z M F pr l hd c
  have h : (((prefixes (XZ d a) pr l).scale ((G:ℝ)^60 / (G:ℝ)^250)).read Z).UB B
      (∑ _α : Fin a.A, ∑ _k : Fin (batch G), ∑ c, e c) := by
    have hf : (G:ℝ)^60 / (G:ℝ)^250 * (G:ℝ)^250 = (G:ℝ)^60 :=
      div_mul_cancel₀ _ (by positivity)
    simp only [prefixes, map_sum, WindowPrice.Test.tap, WindowPrice.Test.scale_run,
      hf, WindowPrice.Test.read_sum]
    apply chargeSum Z
    intro α
    apply chargeSum Z
    intro k
    apply chargeSum Z
    intro c
    exact singleCharge Z a.out hd (by positivity : 0 ≤ (G:ℝ)^60)
      ((XZ d a).value α k c) ((XZ d a).typed α k c) (priorJets d p v a Z M F c) B
      (priorJetSupply d p v a Z M F hc hG htop α k c)
  rw [reducedPrior,WindowPrice.Test.read_add]
  exact (h.sup_left B).mono le_rfl (sup_le le_rfl le_rfl)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prefixOverlap
#print axioms Erdos366.Skeleton.Neutral.priorPrefixUB
