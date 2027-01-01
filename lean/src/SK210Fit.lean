import SK210Trial
import SK210Debit
import SK210Flux

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ

open NumberField Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators

open PowerPrice
attribute [local instance] Cone.costs
variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N)
  (d : PairData181)

local notation "E₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K E₀
local notation "U₀" => system196 d ι₀ (embedding196 K)
local notation "ν[" a "]" => Var (P.Assign a) P.Term

set_option maxHeartbeats 11000000
set_option maxRecDepth 10000

/-- Apply the rotated comparison before zooming. The reference for
both new charges on the right is the unpenalized original trial. -/
theorem fit210 (hs : (U₀).Valid) (V : Finset (FinPlace K))
    {T b α ε κ A₀ : ℝ} (hb : 0 < b) (hε : 0 < ε) (hk : 0 < κ)
    (h : deformation210 P d T b α ε κ A₀) :
    let R := P.rig ι₀ 1 T true b
    let u := wt (P.score 1 T 0 0) b
    R.debit U₀ V (κ/b) u 0 ≤ A₀ + κ/b * (Real.log (Nat.card (P.Assign b))/2) +
      (1 + (∑ v ∈ V, v.place.weight) + κ/ε) * R.drop U₀ u (charges P.weight α b ε) := by
  let := Fintype.ofFinite (P.Assign b)
  obtain ⟨F,fF,nF,i,jF,hj,Λ,fΛ,hΛ,χ,hχ,Y,hY,W,s,M,H,C,B,he,hc,ha,hA⟩ := h
  let : Field F := fF
  let : NumberField F := nF
  let : Fintype Λ := fΛ
  let : Nonempty Λ := hΛ
  let U := U₀
  let R := P.rig ι₀ 1 T true b
  let u := wt (P.score 1 T 0 0) b
  let a := fun v => (Body.view (system196 d i ((embedding196 K).comp jF)).cold.lab
    Y.tap + B v).cost Y.env
  have hfirst := concrete209 d i jF hj χ hχ Y W hk hb hε (sensorW210 P T b α ε)
    (sensorF210 P b α) s M H C B he hc ha V
  rw [hY] at hfirst
  have hm := move210 U P hs V (T := T) (α := α) hb hε hk
    (fun v => κ/b * (Real.log (Nat.card (P.Assign b))/2 + H v)) a hfirst
  dsimp only at hm ⊢
  refine hm.trans (add_le_add ?_ le_rfl)
  rw [arch210 H a (κ/b) (Real.log (Nat.card (P.Assign b))/2) (R.cold U u)]
  exact add_le_add hA le_rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fit210
