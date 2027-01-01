import SK198Exact
import SK198Outside
import SK198Coker3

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


open Global366.SymStep Global366.RealLocal OAI.NumberTheory.Beal.Jets
open Erdos366.Flag Erdos366.HeadBlock
variable {p : Nat.Primes} (v : PPlace E p.val)
  (t : Global366.Test p) (x y c z : E) (T : AtPrime p E (Module.finrank ℚ E) n)

theorem sourceCost198 (he : Even n) (hdet : x*z-y*c=1)
    (h : Source.Exact T v t x y c z) (hn : 0 ≤ t.w)
    (hM : IsUnit (matrix198 t.f n E)) {u : ℝ} (hu : 1 ≤ u) :
    signedCost (slots198 T.branches n) (orders198 p u n (Module.finrank ℚ E))
      (outside ((prism p).const E) _ hM)
      (onBranches198 n (original198 v T.branches x y c z))
      (fun j => u * (t.w * Real.log p.val * ((j.val : ℝ) - (n:ℝ)/2))) =
    Jet.integrand T u * Real.log p.val := by
  have ho := originalFree198 v x y c z T hdet
  have hb := freeBranches198 T.branches n _ (turnDet198 v T.branches t.f hdet)
  have ha (i : Row198 n (Module.finrank ℚ E)) (j : Fin (n+1)) :
      onBranches198 n (original198 v T.branches x y c z) i j =
      ∑ k, onBranches198 n (turned198 v T.branches t.f x y c z) i k *
        (matrix198 t.f n E k j : E) :=
    undoFlag198 t.f (Source.pullback v (T.branches i.2) x)
      (Source.pullback v (T.branches i.2) y) (Source.pullback v (T.branches i.2) c)
      (Source.pullback v (T.branches i.2) z) i.1.2 j
  rw [outside198 _ _ _ _ _ _ ho hb ha,Jet.integrand,old_units T h.1 u]
  have ht : (fun j : Fin (n+1) => u * (t.w * Real.log p.val * ((j.val:ℝ) - (n:ℝ)/2))) =
      fun j => (u*t.w) * Real.log p.val * ((j.val:ℝ) - (n:ℝ)/2) := by
    funext j; ring
  rw [ht]
  have hm := exactEntries198 v t x y c z T h (T.cell u)
  have hring : T.ring = prism p := h.1.1
  rcases T with ⟨F,σ,count,I,cell,meas,weight,nonneg⟩
  change F = prism p at hring
  subst F
  exact centered198 (I (cell u)) he le_rfl hu (mul_nonneg (by linarith : 0 ≤ u) hn)
    _ hb hm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sourceCost198
