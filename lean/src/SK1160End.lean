import SK1159Charge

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


open Gauss Finset
set_option maxHeartbeats 1450000
set_option maxRecDepth 38000
variable {K B X ν J : Type} [Field K] [Field B]
    (σ : K →+* B)

theorem append1160 (T R : Trial K ν X) :
    extend197 σ (append1104 T R) = append1104 (extend197 σ T) (extend197 σ R) := by
  unfold extend197 append1104
  congr 1
  funext i
  cases i <;> rfl

theorem embed1160 (T : Trial K J X) (u : J → ν) :
    extend197 σ (embed1105 T u) = embed1105 (extend197 σ T) u := by
  unfold extend197 embed1105
  congr 1
  funext i k x
  exact MvPolynomial.map_rename _ _ _

theorem chain1160 {n : ℕ} (v : Fin (n+1) → ν) (a : Fin (n+1) → X → K) (x : X) :
    MvPolynomial.map σ (chain1101 v a x) =
      chain1101 v (fun k y => σ (a k y)) x := by
  simp only [chain1101,map_sum,map_mul,map_prod,MvPolynomial.map_C,MvPolynomial.map_X]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.append1160
#print axioms Erdos366.Skeleton.Neutral.embed1160
#print axioms Erdos366.Skeleton.Neutral.chain1160
