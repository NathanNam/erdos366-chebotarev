import SK298Trial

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
theorem fit298 (m : Option ℕ) (hs : (U₀).Valid) (V : Finset (FinPlace K))
    {T b α ε κ A₀ : ℝ} (hb : 0 < b) (hε : 0 < ε) (hk : 0 < κ)
    (h : certificate298 P d m T b α ε κ A₀) :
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
  have hfirst := concrete209 d i jF hj χ hχ Y W hk hb hε (modeW291 P b m.isSome (sensorW210 P T b α ε))
    (sensorF210 P b α) s M H C B he hc ha V
  dsimp only at hfirst
  have hu : sensorW210 P T b α ε + (-ε) • sensorF210 P b α =
      sensorW210 P T b α 0 := by
    rw [uncharge210]
    funext j
    rcases j with j|j <;> simp [sensorW210,PowerPrice.extend,charges]
  have hp := core196 d ι₀ (embedding196 K)
  have hi (δ : ℝ) := compare298 P T b α δ m hp.cold_good
  have hl {v t} (s : U.Ω v t) := compare298 P T b α ε m (hp.good s)
  rw [hY, keep291 P b m.isSome (sensorW210 P T b α ε) α ε,hu] at hfirst
  simp_rw [hi,hl] at hfirst
  rw [← hu] at hfirst
  have hm := move210 U P hs V (T := T) (α := α) hb hε hk
    (fun v => κ/b * (Real.log (Nat.card (P.Assign b))/2 + H v)) a hfirst
  dsimp only at hm ⊢
  refine hm.trans (add_le_add ?_ le_rfl)
  rw [arch210 H a (κ/b) (Real.log (Nat.card (P.Assign b))/2) (R.cold U u)]
  exact add_le_add hA le_rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fit298
