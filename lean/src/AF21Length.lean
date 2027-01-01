import AF21Sum

namespace Erdos366.Fibres
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Global366 Global366.Jet Erdos366.Layer
open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
variable {ι : Type} {r m : ℕ}

variable (pos : ι → Fin m) (τ : ι → Layer.Slot p E)
    (L : Col ((prism p).R E) r →ₗ[(prism p).R E] (ι → (prism p).R E))
    [DecidableEq ι] [Fintype ι]

/-- Common pivot for the whole graph and the scalar fibre containing i. -/
theorem step_cost (h : ExactInputs pos L) (ht : Distinct pos τ)
    (k : ι → ℕ) (i : ι) :
    colength τ L (bump k i) = colength τ L k +
      dots (part pos k (pos i)) (edge (part pos τ (pos i)) (centre pos i)) := by
  have hp (n : ι → ℕ) (j : ι) :
      PrincipalRead (parameter τ) (direction τ) L n j := by
    have hj := single_pivot _ (part_inj pos τ ht (pos j)) (part pos n (pos j)) (centre pos j)
    exact ⟨_,hj.1,fun a => by rw [restrict_readings τ pos L h]; exact hj.2 a⟩
  have hi := single_pivot _ (part_inj pos τ ht (pos i)) (part pos k (pos i)) (centre pos i)
  rw [increment τ L hp k i _ hi.1 (fun a => by rw [restrict_readings τ pos L h]; exact hi.2 a)]
  exact congrArg (colength τ L k + ·)
    (product_charge _ (part_inj pos τ ht (pos i)) (part pos k (pos i)) (centre pos i))

theorem fibre_length (h : ExactInputs pos L) (ht : Distinct pos τ) (q : ι → ℕ) :
    colength τ L q = total pos τ q := by
  refine counts_induct (fun k => colength τ L k = total pos τ k) ?_ ?_ q
  · rw [colength,measured _ _ _ _ (initial τ L),zero_mul]
    simp [total,pairs,dots,part]
  · intro k i ih
    rw [step_cost pos τ L h ht,ih,total_step]

end
end Erdos366.Fibres
