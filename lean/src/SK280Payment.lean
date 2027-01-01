import SK280Height
import SK280Pay
import SK280Bid
import SK280Body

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
variable {K X J I : Type} [Field K] {A : Env X}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype I] [DecidableEq I]
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 10000000
attribute [local instance] Cone.costs
variable [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
variable (d : PairData181)
local notation "U₀" => system196 d ι₀ (embedding196 K)
open Erdos366.Prices.Cut

/-- At every fixed choice of shifts and auxiliary radius, once T is
large this pays the joint polynomial for every positive seed scale.
The bound is the unpenalized cold price at the shifted signal scores. -/
theorem payment280 (κ M : ℝ) (v : ∀ j, P.Term j → ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ {r : ℝ}, 0 < r → ∀ (α ε : ℝ), 0 ≤ ε →
    ∀ (F : IntermediateField K Ω) [Algebra ℚ F] (R : Rig F (P.Assign r) P.Term),
      extend197 F.val.toRingHom R.trial = (P.rig ι₀ 1 T true r).trial →
      let U := system196 d (algebraMap K F) ((embedding196 K).comp F.val.toRingHom)
      let s := PowerPrice.extend (P.Assign r) v 0
      let w := pad (sensorW210 P T r α ε) + fun o : Option ν[r] => (κ/r)*o.elim (-M) s
      let A := powerCostBody280 U R w
      (∀ (a : ∀ i, P.Term (0,i)) (b : ∀ i, P.Term (1,i)) (c : I → F) (D : ℕ),
        (deform197 R.trial (wire250 (S:=Fin 2 × I) R D (sheet279 a b c))).mapCoeff
          (U.arena.eval w) ∈ A.lower) ∧
      (Body.view U.cold.lab R.trial.tap + A).cost R.trial.env ≤
        (P.rig ι₀ 1 T true r).cold U₀ (wt (numerator280 P T κ v) r) := by
  filter_upwards [pay280 P κ M v] with T hT
  intro r hr α ε hε F _ R he U s w A
  obtain ⟨hs,hp⟩ := ready280 P α ε κ M v hr hT
  constructor
  · intro a b c D
    exact cold280 U R _ (height280 P F R he) w hs
      (guards280 P T r α ε κ M s hr hε (fun _ _ => rfl)) a b c D (fun i => hp i (a i) (b i))
  · exact bid280 P d F R he w hs _ (signal280 P T r α ε κ M s)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.payment280
