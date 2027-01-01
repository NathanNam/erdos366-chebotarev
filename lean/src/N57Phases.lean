import N57Signal
namespace Erdos366.Noise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {ι n S : Type} [Fintype ι] [Fintype n] [DecidableEq n]
variable (ρ : ι → ℝ)
variable (l : List (SignalNode ι S n)) (e k : n → ι) (p : n → ℝ)
variable [Fintype S] [DecidableEq ι]

def tail (p : n → ℝ) : Matrix n n ℂ := diagonal (fun i => (Real.sqrt (p i) : ℂ))

def H (z : ι → ℂ) : ℂ :=
  correction (tail p) k (family ρ l) (rotateRow ρ e) z

def observation {α : Type} [Fintype α] (v : α → ℂ) (z : ι → ℂ) : ℝ :=
  average (tail p) k (family ρ l) (rotateRow ρ e) v z

omit [DecidableEq ι] [Fintype S] in
theorem family_disk (z : ι → ℂ) (hz : z ∈ disk ρ) (s : S) :
    ∀ d ∈ nodes (family ρ l s), Admissible d.node.rot z := by
  intro d hd
  obtain ⟨u,hu⟩ := family_rows ρ l s d hd
  rw [hu]; exact row_disk ρ u hz

omit [DecidableEq ι] [Fintype S] in
theorem family_zero (s : S) :
    ∀ d ∈ nodes (family ρ l s), d.node.rot 0 = 0 := by
  intro d hd
  obtain ⟨u,hu⟩ := family_rows ρ l s d hd
  rw [hu]; exact row_zero ρ u

omit [DecidableEq ι] [Fintype S] in
theorem family_torus {z : ι → ℂ} (hz : z ∈ torus ρ) :
    BoundaryAt (family ρ l) (rotateRow ρ e) z := by
  refine ⟨?_,row_torus ρ e hz⟩
  intro s d hd
  obtain ⟨u,hu⟩ := family_rows ρ l s d hd
  rw [hu]; exact row_torus ρ u hz

theorem source_value [Nonempty S] (hp : ∀ i, 0 ≤ p i) (z : ι → ℂ) :
    predicted (tail p) k (family ρ l) (rotateRow ρ e) z =
      (∑ i, p i) + 2 * (l.map nodeB).sum + (H ρ l e k p z).re := by
  have ht : ((tail p)ᴴ * tail p).trace = ∑ i, (p i : ℂ) := tail_diagonal p hp
  rw [predicted,ht,← Complex.ofReal_sum,Complex.ofReal_re,sum_B]; rfl

end
end Erdos366.Noise
