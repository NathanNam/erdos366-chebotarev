import SK1118End
import SK1119End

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


open Gauss MvPolynomial Erdos366.Hermite
set_option maxHeartbeats 2400000
set_option maxRecDepth 65000
variable {Λ X F J : Type} [Field F] [NumberField F] [Fintype Λ] {D : Λ → Type} [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (T : Trial F J X)
    (r : ∀ a, D a → Fin (N a+1) → X → F) (n : ℕ) (H : ℝ)
    (hr : ∀ a i k u, IsIntegral ℤ (r a i k u))
local notation "ν₀" => Layout1106 D N J n
local notation "T₀" => joint1106 N T r n H hr
variable {K : Type} [Field K] (ι : K →+* F)
    {I : Λ → Type} [∀ a, Fintype (I a)] [∀ a, DecidableEq (D a)] (b : ℕ)
    (W : InfinitePlace F → ∀ a, Plan692 (I a) (D a) (N a))
    (R : ∀ v a, Run692 K (W v a) (v.embedding.comp ι))
    (Z : InfinitePlace F → ∀ a, Matrix (D a) (D a) (MvPolynomial (I a) K))
    (c : InfinitePlace F → ∀ a, D a → Fin (N a+1) → X → F)

def actual1120 (v : InfinitePlace F) : X → (T₀).gears.idx → MvPolynomial (Option ν₀) F :=
  array1118 N T r n H hr b
    (fun a => ray1113 (W v a) (R v a) ι (place1076 a) (r a) (c v a))
    (fun a => placed1119 (W v a) ι (place1076 a) (Z v a))

theorem specialize1120 : ∀ v u,
    Erdos366.Prices.Cut.atOne (actual1120 N T r n H hr ι b W R Z c v u) =
      (T₀).gears.coeff u := by
  intro v u
  unfold actual1120
  apply restore1118
  intro a x i
  exact atRay1114 (W v a) (R v a) ι (place1076 a) (r a) (c v a) x i

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.actual1120
#print axioms Erdos366.Skeleton.Neutral.specialize1120
