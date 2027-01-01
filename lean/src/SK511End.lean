import SK510End
import SK496End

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


open Gauss PowerPrice OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators
attribute [local instance] Cone.costs
variable {K X : Type} [Field K] [NumberField K] [IsGalois ℚ K] {A : Env X}
  [Fintype X] [Nonempty X]
  (d : PairData181)
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
local notation "S₀" => system196 d ι₀ (embedding196 K)
open scoped ComplexConjugate
open WindowPrice

open Erdos366.PacketCosts WindowPrice.Pool Mean
set_option maxHeartbeats 850000

theorem literal511 (Z : Gauss.Zoom S₀) (v₀ : FinPlace K)
    (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)
    (hw : Z.WindowProtocol) (sys : WindowPrice.System K)
    (hrep : Represents sys (Z.coldLab v₀)) (hwarm : sys.W = (realFrame Z v₀).W)
    (B : Test K A) (W : Fin 2 → Win K A) (β : Fin 2 → Band) (H : Fin 2 → ℝ)
    (hp : ∀ s, (W (partner431 s)).cut.I ≤ (W s).cut.J)
    (hd : ∀ s, (W s).d = 1)
    (b : InfinitePlace K → Prop)
    (hc : ∀ φ : K →+* ℂ, b (InfinitePlace.mk φ) → ∀ x, φ ((W 1).x x : K) = conj (φ ((W 0).x x : K)))
    (hr : Sensor.ratio (β 1) = Sensor.ratio (β 0))
    (y : ℝ) (hy : 1 ≤ y)
    (hcap : ∀ i, (𝔼 φ : K →+* ℂ, 𝔼 x, (‖φ ((W i).x x : K)‖^2 + 1)) ≤ y^2)
    (ht : B.Taps) (hl : B.Literal) :
    let T := B + ∑ i, Test.win (W i) (β i) (H i)
    ∑ v ∈ V, v.place.weight * (sys.C.cost T - (sys.W v κ).cost T) ≤
      κ * (𝔼 φ : K →+* ℂ, goal509 (b (InfinitePlace.mk φ)) ((W 0).cut.I.mass / (β 0).lo) ((W 1).cut.I.mass / (β 1).lo)
        (Sensor.ratio (β 0)) y) := by
  obtain ⟨t,h⟩ := match496 B W β H ht hl
  have he := paired510 (Mux.solo t W β H) d Z v₀ V hk hp hd b hc hr y hy hcap hw sys hrep hwarm _ h
  exact he

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.literal511
