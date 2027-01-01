import SK258Arch
import SK258Score
import SK258Ice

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


open PowerPrice Finset
open scoped Matrix.Norms.L2Operator BigOperators
variable {K X J : Type} [Field K] {A : Env X}
  [Fintype X] [Nonempty X] [Fintype J]
  (P : WindowPrice.Mux K A J (Fin 2) 1)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 10000000
attribute [local instance] Cone.costs
variable [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
variable (d : PairData181)
local notation "U₀" => system196 d ι₀ (embedding196 K)
open Asymptotic

def gain258 (α κ q t m n y : ℝ) : ℝ :=
  ∑ i, P.weight i * ∑ j : Fin 2, Sensor.prob (P.base i) j * β258 P α κ q t m n y i j

theorem limit258 (Z : Gauss.Zoom U₀) (v₀ : FinPlace K) (α κ q t m n y : ℝ) :
    Tracks (fun T => Asymptotic.mk Z.U fun j : Z.I => budget257 P d T α κ q t m n y (Z.b j))
      (average258 P κ q t m n y - gain258 P α κ q t m n y) := by
  intro ε hε
  have hs := (shared196 d K).1
  filter_upwards [difference258 Z P hs v₀ (β258 P α κ q t m n y) ε hε] with T hT
  unfold budget257
  rw [mk_add,arch258,frozen258,Near,map_sub]
  change Near (_ - _) (-gain258 P α κ q t m n y) ε at hT
  rw [Near,map_neg] at hT
  convert hT using 2
  abel

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gain258
#print axioms Erdos366.Skeleton.Neutral.limit258
