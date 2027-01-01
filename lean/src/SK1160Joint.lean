import SK1160End
import SK332Map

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


open Gauss Finset PowerPrice
set_option maxHeartbeats 2600000
set_option maxRecDepth 58000
variable {K B X ν J : Type} [Field K] [Field B] (σ : K →+* B)
    {Λ : Type} {D : Λ → Type} [Fintype Λ] [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (T : Trial K J X) (r : ∀ a, D a → Fin (N a+1) → X → K)
    (n : ℕ) (H : ℝ)

theorem joint1160 (hr : ∀ a i k u, IsIntegral ℤ (r a i k u)) :
    extend197 σ (joint1106 N T r n H hr) =
      joint1106 N (extend197 σ T) (fun a i k u => σ (r a i k u)) n H
        (fun a i k u => IsIntegral.map σ.toIntAlgHom (hr a i k u)) := by
  unfold joint1106
  rw [append1160,embed1160]
  congr 1
  unfold extend197 actual1102
  congr 1
  funext i k x
  simp only [map_mul,map_pow,chain1160]
  split <;> simp

theorem cut1160 {ι : J → Type} [Fintype J] [∀ i, Fintype (ι i)] [Fintype X] [Nonempty X]
    (R : Rig K X ι) (b : ℕ) (hb : 0 < b) (hsize : b^2 ≤ Nat.card X) :
    extend197 σ (cut1158 R b hb hsize) = cut1158 (mapped332 R σ) b hb hsize := by
  unfold extend197 cut1158
  congr 1
  funext s k x
  simp only [Rig.trial,map_mul,map_pow,Rig.signal,map_sum,sig,MvPolynomial.map_X,
    MvPolynomial.map_C,mapped332]
  unfold PowerPrice.mark
  split <;> simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.joint1160
#print axioms Erdos366.Skeleton.Neutral.cut1160
