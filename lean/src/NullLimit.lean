import NullCost

/-! The precise limit for a whole finite list of rows. The hypotheses
are the three single-profile energy limits needed from the null extension
argument. The meshes, leaves and algebraic plans can vary with the cutoff. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
open Net
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {x y c d : K}
namespace Tail
variable {r k : ℕ}


theorem cost_limit (D : ℕ → Inputs x y P S (Leaves r k) n)
    (s : P → Aut K → ℝ → Prop) (b : ℕ → Marks K P (Fin (2^k)))
    (hd : ∀ m, (D m).depth = depth r k) (hm : ∀ m, (D m).marked = marks s (b m))
    (w : P → ℝ)
    (h₁ : ∀ i, Tendsto (fun m => (D m).mesh.value (bit (s i))) atTop (𝓝 (w i)))
    (h₂ : ∀ i j, Tendsto (fun m => (D m).mesh.value (indicator (b m) i j)) atTop (𝓝 0))
    (h₃ : ∀ i, Tendsto (fun m =>
      (D m).mesh.value (combined r (bit (s i)) (counts (b m) i))) atTop
        (𝓝 ((copies r:ℝ)^2 * w i))) :
    Tendsto (fun m => dispersion (D m).build.data (Module.finrank ℚ K) (fieldDisc K)) atTop
      (𝓝 ((copies r:ℝ) * ∑ i, w i)) := by
  rw [mul_sum]
  unfold dispersion
  apply tendsto_finsetSum
  intro i _
  have hh := tendsto_finsetSum univ (fun j _ => h₂ i j)
  have h := (((h₁ i).const_mul ((copies r:ℝ)*((copies r:ℝ)+1))).add
    (hh.const_mul ((2:ℝ)^(r+k)))).sub (h₃ i)
  simp only [sum_const_zero,mul_zero,add_zero] at h
  rw [show (copies r:ℝ) * w i =
    (copies r:ℝ) * ((copies r:ℝ)+1) * w i - (copies r:ℝ)^2 * w i by ring]
  exact h.congr' (Eventually.of_forall fun m =>
    (finite_cost (D m) s (b m) (hd m) (hm m) i).symm)

end Tail
end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
open Tail
#print axioms cost_limit
