import SK155End
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

/- Embedding averages do not see a precomposition by an automorphism. -/
omit [IsGalois ℚ E] in
theorem avgLogTwist (g : Gal(E/ℚ)) (z : E) :
    RowSystem.avgLog (g z) = RowSystem.avgLog z := by
  let π : (E →ₐ[ℚ] ℂ) ≃ (E →ₐ[ℚ] ℂ) :=
    { toFun := fun τ => τ.comp g.toAlgHom
      invFun := fun τ => τ.comp g.symm.toAlgHom
      left_inv := by intro τ; ext a; simp
      right_inv := by intro τ; ext a; simp }
  unfold RowSystem.avgLog
  exact congrArg (fun x : ℝ => x / (Module.finrank ℚ E : ℝ))
    (Equiv.sum_comp π (fun τ => Real.log ‖τ z‖))

omit [IsGalois ℚ E] in
theorem weightDistribute {I : Type} (pr : Finset Nat.Primes) (A : Finset I)
    (F : (p : Nat.Primes) → PPlace E p.val → I → ℝ) :
    weighted E pr (fun p v => ∑ i ∈ A, F p v i) =
    ∑ i ∈ A, weighted E pr (fun p v => F p v i) := by
  unfold weighted
  rw [Finset.sum_comm (s := A)]
  refine sum_congr rfl fun p _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

omit [IsGalois ℚ E] in
theorem weightFactor (pr : Finset Nat.Primes) (F : (p : Nat.Primes) → PPlace E p.val → ℝ)
    (a : ℝ) :
    weighted E pr (fun p v => F p v * a) = weighted E pr F * a := by
  simp only [weighted,sum_mul,mul_assoc]

variable (b : Stage d)

/-- Support mentions only open cells. Take their midpoint, then use
the absolute-value identity on the half-open cell including its left endpoint. -/
theorem endpointUnit (hD : d.Regular) (hs : support d b) (g : Gal(E/ℚ))
    (m : ℕ) (hm : m < d.mesh.N) (p : Nat.Primes) (hp : p ∉ b.pr)
    (v : PPlace E p.val) :
    v.val.abv (g (transformedDet d b g (d.mesh.z m))) = 1 := by
  have hlt : d.mesh.z m < d.mesh.z (m+1) :=
    d.mesh.increasing (show m ≤ d.mesh.N from hm.le) (show m+1 ≤ d.mesh.N from hm)
      (Nat.lt_succ_self m)
  let u := (d.mesh.z m + d.mesh.z (m+1)) / 2
  have hu : u ∈ Set.Ioo (d.mesh.z m) (d.mesh.z (m+1)) := by
    constructor <;> dsimp only [u] <;> linarith
  have h := (hs.2 p hp v).2.2.2.2 g ⟨m,hm⟩ u hu
  exact (stage_det_on_cell d b hD g ⟨m,hm⟩ u ⟨hu.1.le,hu.2⟩ p v).symm.trans h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.avgLogTwist
#print axioms Erdos366.Skeleton.Neutral.weightDistribute
#print axioms Erdos366.Skeleton.Neutral.weightFactor
#print axioms Erdos366.Skeleton.Neutral.endpointUnit
