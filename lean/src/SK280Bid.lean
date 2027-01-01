import SK280Pad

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
  [Fintype X] [Nonempty X] [Fintype J] [Fintype I]
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 10000000
attribute [local instance] Cone.costs
variable [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
variable (d : PairData181)
local notation "U₀" => system196 d ι₀ (embedding196 K)

/-- No charge for the auxiliary coordinate remains. The original
signals are read at their shifted weights with zero power penalties. -/
theorem bid280 {T r : ℝ} (F : IntermediateField K Ω)
    (R : Rig F (P.Assign r) P.Term)
    (hY : extend197 F.val.toRingHom R.trial = (P.rig ι₀ 1 T true r).trial)
    (w : Option ν[r] → ℝ) (hs : ∀ i k, 0 < w (some (.inl ⟨i,k⟩)))
    (v : ∀ j, P.Term j → ℝ) (hv : ∀ j k, w (some (.inl ⟨j,k⟩)) = v j k) :
    let U := system196 d (algebraMap K F) ((embedding196 K).comp F.val.toRingHom)
    (Body.view U.cold.lab R.trial.tap + powerCostBody280 U R w).cost R.trial.env ≤
      (P.rig ι₀ 1 T true r).cold U₀ v := by
  intro U
  rw [padPower280 U R w hs v hv]
  refine (padLe226 _ _ _ _ (good196 _ d.r.good)).trans ?_
  change R.trial.price (restrict196 d.r.arena ((embedding196 K).comp F.val.toRingHom))
    d.r.lab (PowerPrice.extend (P.Assign r) v 0) ≤ _
  rw [← price197 d F.val.toRingHom (embedding196 K) R.trial d.r.lab, hY]
  exact le_rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bid280
