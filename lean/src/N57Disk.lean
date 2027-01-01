import N57Average
namespace Erdos366.Noise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {ι n S : Type} [Fintype ι] [Fintype n] [DecidableEq n]
variable (ρ : ι → ℝ)

def disk : Set (ι → ℂ) := Set.univ.pi (fun i => Metric.closedBall 0 (Real.exp (ρ i)))

def torus : Set (ι → ℂ) := {z | ∀ i, ‖z i‖ = Real.exp (ρ i)}

omit [Fintype ι] in
theorem disk_compact : IsCompact (disk ρ) :=
  isCompact_univ_pi (fun _ => isCompact_closedBall _ _)

omit [Fintype ι] in
theorem torus_subset : torus ρ ⊆ disk ρ := by
  intro z hz i _
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (hz i).le

def row (e : n → ι) : (ι → ℂ) →L[ℂ] (n → ℂ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (e i))

def rotateRow (e : n → ι) : (ι → ℂ) → Matrix n n ℂ :=
  phases (row e) (ρ ∘ e)

variable (e : n → ι) {z : ι → ℂ}

theorem row_disk (hz : z ∈ disk ρ) : Admissible (rotateRow ρ e) z := by
  apply phases_disk
  intro i
  have h := hz (e i) (Set.mem_univ _)
  rw [Metric.mem_closedBall,dist_zero_right] at h
  exact h

theorem row_torus (hz : z ∈ torus ρ) : (rotateRow ρ e z)ᴴ * rotateRow ρ e z = 1 :=
  phases_torus _ _ (fun i => hz (e i))

omit [Fintype n] in
theorem row_zero : rotateRow ρ e 0 = 0 := phases_zero _ _

end
end Erdos366.Noise
