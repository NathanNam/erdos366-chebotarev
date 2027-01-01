import SK241Quad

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


open Matrix
open scoped Matrix.Norms.L2Operator

/-- The global antilinear fixed point restricts to a solution in
each two-coordinate block. The real pairing thus adds over blocks. -/
theorem quad279 {ι : Type} [Fintype ι] [DecidableEq ι] (c : ι → ℂ)
    (h : ∀ k, ‖c k‖ < 1) (u : Fin 2 × ι → ℂ)
    (hn : ‖Matrix.blockDiagonal (fun k => !![(0:ℂ),c k;c k,0])‖ < 1) :
    Erdos366.Change.Q (Matrix.blockDiagonal (fun k => !![(0:ℂ),c k;c k,0])) u =
      ∑ k, Erdos366.Change.Q !![(0:ℂ),c k;c k,0] ![u (0,k),u (1,k)] := by
  obtain ⟨v,hv⟩ := (Erdos366.Change.solution hn u).exists
  rw [Erdos366.Change.Q_eq hn hv,dotProduct,Fintype.sum_prod_type_right,Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hu : ![u (0,k),u (1,k)] = fun i : Fin 2 => u (i,k) := by
    funext i
    fin_cases i <;> rfl
  have hs : (fun i : Fin 2 => v (i,k)) +
      !![(0:ℂ),c k;c k,0] *ᵥ star (fun i : Fin 2 => v (i,k)) =
      fun i : Fin 2 => u (i,k) := by
    funext i
    simpa only [Pi.add_apply,mulVec,dotProduct,Fintype.sum_prod_type,
      blockDiagonal_apply',ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      Pi.star_apply] using congrFun hv (i,k)
  rw [hu,Erdos366.Change.Q_eq ((pairNorm241 _).trans_lt (h k)) hs]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.quad279
