import SK226Arch
import SK226Charge
import SK226Places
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

/-- Concrete deformation at each scale of the active sensors. No bound on
the extension degree and no deformation hypothesis are assumed. The
chosen family ignores the additional variable. Its two shifts are zero. -/
theorem identity226 (T α : ℝ) {b ε κ : ℝ}
    (hb : 0 < b) (hε : 0 ≤ ε) :
    deformation210 P d T b α ε κ (bill226 P b α κ) := by
  let := Fintype.ofFinite (P.Assign b)
  obtain ⟨F,hF,_,Y,hY⟩ := sensorField210 P T b ∅
  let nf : NumberField F := NumberField.of_module_finite K F
  let i := algebraMap K F
  let j := F.val.toRingHom
  let U := system196 d i ((embedding196 K).comp j)
  let B := padBody226 Y U.arena U.cold (sensorW210 P T b α ε)
  let H := fun v : InfinitePlace F =>
    (Fintype.card D : ℝ) * Real.log (Nat.card (P.Assign b)) / 2 +
      b/2 * rate226 P α (v.embedding.comp i)
  have hij : j.comp i = ι₀ := rfl
  refine ⟨F,inferInstance,nf,i,j,hij,ν[b] → Bool,inferInstance,inferInstance,
    sign226 F,root226,Y,hY,fun _ => padW226 Y,fun _ _ => 0,fun _ => 0,H,0,
    fun _ => B,fun _ x => padOne226 Y x,?_,?_,?_⟩
  · intro v
    have hz : (fun o : Option ν[b] => (κ/b) * o.elim (-(0:ℝ)) (fun _ => 0)) = 0 := by
      funext o
      cases o <;> simp
    rw [hz,add_zero]
    exact padMember226 Y U.arena U.cold _
  · intro v z hz
    have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
    obtain ⟨τ,ht⟩ := Emb.exists_comp_eq j v.embedding
    have he : τ.comp ι₀ = v.embedding.comp i := by rw [← hij,← RingHom.comp_assoc,ht]
    have hh := torus226 P j τ (T := T) (α := α) hb Y hY z hz
    rw [he,ht] at hh
    exact hh
  · rw [← billExact226 P i α κ hb]
    refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_
      (Place.inf v).weight_pos.le
    exact add_le_of_nonpos_right (sub_nonpos.mpr
      (charge226 P d (T := T) (α := α) hb hε i j Y hY))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.identity226
