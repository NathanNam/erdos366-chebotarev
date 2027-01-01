import SK1798Tree
import SK1782End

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
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1530 d sys p₀ pr cap Z C shape current G)
set_option maxRecDepth 22500
set_option maxHeartbeats 3600000

theorem live1798 (hu : layoutRun1782 d sys p₀ pr cap Z C shape current r)
    (t : List (Move1493Wide d G cap)) (ht : t.length < G) (j : Fin (G^2)) :
    let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
    ∀ (a : Fin q.p.A) (i : Alphabet d),
      let c := liveCell1552 d sys p₀ pr cap Z C shape current r t j a i
      built1778 c.leaf r.δ Erdos366.ShadowAngles.ambient r.tree c.B c.back c.body c.out := by
  intro q a i
  let v := pre1540 d sys p₀ pr cap Z C shape current r t j
  let f := word1509Wide d p₀ t v (a,i)
  let g := frames r.B (letter1518 d ∘ f) r.F r.M
    (toFrame1505 (r.start (reserveIndex1513 d f))) (t.length + 1)
  have h : layoutFrame1782 g := by
    unfold g
    rw [frames,dite_eq_left ht,Erdos366.Paths.inside,dite_eq_left (Nat.lt_succ_self _)]
    exact hu _ _
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.live1798
