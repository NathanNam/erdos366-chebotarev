import SK1692End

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


open Erdos366.DriftGate Erdos366.QuotientTerm Erdos366.SourceCost Erdos366.Paths
open Erdos366.RawPacket (occurs)
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1530 d sys p₀ pr cap Z C shape current G)

theorem tree1798 :
    Erdos366.SameGate.Separate r.tree ∧ (∀ l, occurs l r.tree) ∧ depth r.tree = depth shape :=
  ⟨r.sep,r.all,r.dep⟩

theorem down1798 (hg : 0 < G) (hd : 40*depth shape ≤ G) : Downward G r.tree d.depth := by
  obtain ⟨small,pad⟩ := fit_padding hg r.ready.1 hd
  exact down_tree r.aligned r.centered r.ord r.sep r.all (fun l => congrFun r.level l)
    small (by rw [r.dep]; exact pad)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tree1798
#print axioms Erdos366.Skeleton.Neutral.down1798
