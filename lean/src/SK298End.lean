import SK298Fit
import SK260Pass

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


open Gauss OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators

open PowerPrice Asymptotic
attribute [local instance] Cone.costs
variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N)
  (d : PairData181)

local notation "E₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K E₀
local notation "U₀" => system196 d ι₀ (embedding196 K)

set_option maxHeartbeats 11000000
set_option maxRecDepth 10000

/-- The uncharged warm debit is bounded by the joint deformation
budget plus the exact loss rate. One need not optimize the finite
assignment cardinal, nor pay for the number of phase samples. -/
theorem sensor298 (Z : Gauss.Zoom U₀) (v₀ : FinPlace K) :
    ∀ᶠ T : ℝ in atTop, ∀ (V : Finset (FinPlace K)) (α κ : ℝ), 0 < κ →
    ∀ (g : ∀ v, Z.Z v κ → ℝ),
    (∀ v ∈ V, Mean.Bdd (g v)) →
    (∀ v ∈ V, ∀ z, const Z.U (g v z) ≤
      frozen Z (fun n => P.rig ι₀ 1 T true n) (P.score 1 T 0 0) -
      warm Z (fun n => P.rig ι₀ 1 T true n) (P.score 1 T 0 0) z) →
    ∀ (L : ℝ → ℕ → ℝ) (C : ℝ),
    (∀ ε, 0 < ε → (mk Z.U fun j => L ε (Z.b j)) ≤ const Z.U C) →
    (∀ ε, 0 < ε → ∀ n : ℕ, 0 < n → ∃ m, certificate298 P d m T n α ε κ (L ε n)) →
    (∑ v ∈ V, v.place.weight * Z.mean v κ (g v)) ≤
       C + κ * ∑ i, P.weight i * lossRate α := by
  have hs := (shared196 d K).1
  filter_upwards [zoom210 P Z v₀ hs] with T hz
  intro V α κ hk g hb hg L C hL h
  refine hz V α κ hk g hb hg L C hL ?_
  intro ε hε n hn
  obtain ⟨m,hm⟩ := h ε hε n hn
  exact fit298 P d m hs V (Nat.cast_pos.mpr hn) hε hk hm

/-- Choose the coordinates and the clearing exponent afresh at each finite scale. For marker
windows the denominators are one, so the dues vanish. -/
theorem window298 (Z : Gauss.Zoom U₀) (v₀ : FinPlace K)
    (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)
    (hd : ∀ i, (P.win i).d = 1) (C : ℝ)
    (h : ∀ δ, 0 < δ → ∀ᶠ T : ℝ in atTop,
      ∃ (α A₀ : ℝ) (L : ℝ → ℕ → ℝ),
        A₀ + κ * ∑ i, P.weight i * lossRate α ≤ C + δ ∧
        (∀ ε, 0 < ε → (mk Z.U fun j => L ε (Z.b j)) ≤ const Z.U A₀) ∧
        ∀ ε, 0 < ε → ∀ n : ℕ, 0 < n → ∃ m,
          certificate298 P d m T n α ε κ (L ε n)) :
    (∑ v ∈ V, v.place.weight * (P.cost (Z.coldLab v₀) 0 -
      Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0))) ≤ C := by
  refine pass260 Z P (shared196 d K).1 v₀ V hk hd _ ?_
  intro δ hδ
  filter_upwards [sensor298 P d Z v₀,h δ hδ] with T hs ht
  intro g hb hg
  obtain ⟨α,A₀,L,hA,hL,hd'⟩ := ht
  exact (hs V α κ hk g hb hg L A₀ hL hd').trans hA


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sensor298
#print axioms Erdos366.Skeleton.Neutral.window298
