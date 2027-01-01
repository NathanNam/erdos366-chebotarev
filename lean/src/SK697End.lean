import SK696End
import SK688End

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


open PowerPrice Sensor WindowPrice Erdos366.Chain
variable {K I D X J : Type} [Field K] {A : Env X} [Fintype D] [DecidableEq D]
    {bs : List (Link I D)} {e : D → I}
    (P : Mux K A J D bs.length) (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (ρ : I → ℝ) (κ : ℝ)
set_option maxHeartbeats 5500000
set_option maxRecDepth 19000

open Gauss Erdos366.Prices.Cut OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {F L : Type} [Field F] [Field L] (α : ℝ) (M H b η : ℝ) (C : D → ℝ)
local notation "ν₀" => Var (P.Assign b) P.Term
local notation "R₀" => amplitudes691 C (track691 bs e ρ)

def weights697 : Option ν₀ → ℝ :=
  pad (modeW291 P b true (sensorW210 P H b α η)) +
    fun o => (κ/b) * o.elim (-M) (shift384 P b C R₀ 1)

theorem weight697 (i : D) (j : Fin (bs.length+1)) :
    weights697 (e:=e) P ρ κ α M H b η C (some (pulse290 P b i j)) =
      (loss395 P H i j + κ*track691 bs e ρ i j)/b := by
  change modeW291 P b true (sensorW210 P H b α η) (pulse290 P b i j) +
    (κ/b) * targets384 C R₀ 1 i j = _
  rw [pulse395,reproduce691,div_mul_eq_mul_div,add_div]

theorem observed697 (v : AbsoluteValue L ℝ) (f : F →+* L)
    (z : Option ν₀ → L) (hz : ∀ o, v (z o) = Real.exp (-(weights697 (e:=e) P ρ κ α M H b η C o))) :
    let ev := ev331 (noise298 P b) f z
    v (z none) = Real.exp (κ*M/b) ∧
    ∀ j, v (ev (coords675 P b hb j)) = Real.exp (-(gridCost696 P hb ρ κ H j/b)) := by
  intro ev
  constructor
  · rw [hz]
    change Real.exp (-(0+(κ/b)*(-M))) = _
    rw [zero_add,mul_neg,neg_neg,div_mul_eq_mul_div]
  intro j
  obtain ⟨q,rfl⟩ := hb.surjective j
  simp only [coords675,gridCost696,label662,ev]
  rcases q with i | ⟨j,i⟩
  · simp only [Sum.elim_inl,pulseEval396,hz,weight697,track691,Fin.cases_zero,
      Erdos366.Affine.label]
  · simp only [Sum.elim_inr,pulseEval396,hz,weight697,track691,Fin.cases_succ,
      Erdos366.Affine.label]

theorem zero697 (j : Option ν₀) (hj : j ∈ unitSet302 (noise298 P b)) :
    weights697 (e:=e) P ρ κ α M H b η C j = 0 := by
  obtain ⟨i,hi,rfl⟩ := mem302 hj
  change modeW291 P b true (sensorW210 P H b α η) i + κ/b * shift384 P b C R₀ 1 i = 0
  rw [quiet298 P H b α η i hi,noise384 P b C R₀ 1 i hi,mul_zero,add_zero]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.weights697
#print axioms Erdos366.Skeleton.Neutral.weight697
#print axioms Erdos366.Skeleton.Neutral.observed697
#print axioms Erdos366.Skeleton.Neutral.zero697
