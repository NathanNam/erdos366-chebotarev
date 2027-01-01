import SK1285End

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


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 11500000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (U : ∀ i, Win K (signal1256 Q i))
    (b : ℕ) (w : P₀ → F) (e : K →+* F)
open Gauss PowerPrice Erdos366.Noise
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators


variable (S c off : ℝ)
open Erdos366.Chain Erdos366.Head Erdos366.Sim

open Matrix
abbrev edgeVars1286 (u : Fin Q.k) := Edge1074 (col1276 Q u) (levels1276 Q u)
theorem projection1286 {I D : Type} [Fintype D] [DecidableEq D]
    (r : Link I D) (g : (∀ u, (A u).X) → D → ℂ) :
    charge746 r (fun s : sample1254 pp => g (fun i => (pp i).pr (s i))) =
      charge746 r g := by
  simp only [charge746,← expect1136]
  have h := uniform1182 pp (fun x => (star (g x) ⬝ᵥ r.G *ᵥ g x).re -
      (g x ⬝ᵥ r.K *ᵥ g x).re)
  have ei : (fun x y : Fin n => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (Fin n)) := Subsingleton.elim ..
  rw [ei] at h
  exact congrArg (fun y => (y + r.G.trace.re)/2) h

theorem half1286 (τ : K →+* ℂ) (u : Fin Q.k)
    (W : Plan692 (edgeVars1286 Q u) (col1276 Q u) (levels1276 Q u)) :
    half1140 (N:=levels1276 Q) (I:=edgeVars1286 Q) (D:=col1276 Q) u W (data1285 Q pp τ u) =
    half1140 (N:=levels1276 Q) (I:=edgeVars1286 Q) (D:=col1276 Q) u W (input1187 Q τ u) := by
  unfold half1140 target1138
  rw [cost746,cost746]
  congr 3
  refine sum_congr rfl fun j _ => ?_
  exact projection1286 pp (W.bs.get j) (fun s => input1187 Q τ u s j.rev.val - W.μ j.rev.val)

theorem cost1286 (W : (K →+* ℂ) → ∀ u, Plan692 (edgeVars1286 Q u) (col1276 Q u) (levels1276 Q u))
    (m : ℕ) (ε : ℝ) (τ : K →+* ℂ) :
    cost1149 W (data1285 Q pp) b m ε τ = cost1149 W (input1187 Q) b m ε τ := by
  unfold cost1149
  refine sum_congr rfl fun u _ => ?_
  rw [half1286 Q pp τ u (W τ u)]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.edgeVars1286
#print axioms Erdos366.Skeleton.Neutral.projection1286
#print axioms Erdos366.Skeleton.Neutral.half1286
#print axioms Erdos366.Skeleton.Neutral.cost1286
