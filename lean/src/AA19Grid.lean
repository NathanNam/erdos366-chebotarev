import AA19Profile

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open OAI.NumberTheory.Beal.Profile
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets Erdos366.Cyclic
open scoped Classical
variable {p : Nat.Primes} {β γ : Type} {m : ℕ}

def grid_index (N : ℕ) (d v u : ℝ) : Fin (N+1) :=
  ⟨min N ⌊u*v/d⌋₊,Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem grid_measurable {ι : Type} [Fintype ι] (N : ℕ) (d : ℝ) (v : ι → ℝ)
    (y : ι → Fin (N+1)) :
    MeasurableSet {u : ℝ | (fun j => grid_index N d (v j) u) = y} := by
  rw [show {u : ℝ | (fun j => grid_index N d (v j) u) = y} =
      ⋂ j, {u : ℝ | min N ⌊u*v j/d⌋₊ = (y j).val} by
    ext u
    simp only [mem_ofPred_eq,mem_iInter,funext_iff,Fin.ext_iff,grid_index]]
  refine MeasurableSet.iInter fun j => ?_
  have hf : Measurable (fun u : ℝ => min N ⌊u*v j/d⌋₊) := by fun_prop
  exact hf (measurableSet_singleton (y j).val)

/-- A cell of zero incidence can have an arbitrary color, including an
unattainable one. Use the base point 1 there if the piece is empty. -/
theorem grid_sample {A : Family p β} {pad : Bool}
    (c : ℝ → γ) (i : Cell A pad γ) :
    ∃ r ∈ base p, ∀ u ∈ piece c i, c r = c u := by
  by_cases h : (piece c i).Nonempty
  · obtain ⟨r,hr⟩ := h
    exact ⟨r,hr.1.1,fun u hu => hr.2.trans hu.2.symm⟩
  · exact ⟨1,⟨le_rfl,Read366.pgt p⟩,fun u hu => False.elim (h ⟨u,hu⟩)⟩

theorem grid_mono {H d u a b : ℝ} (hd : 0 < d) (hu : u ∈ base p) (hab : a ≤ b) :
    grid_index ⌊(p.val:ℝ)*H/d⌋₊ d a u ≤ grid_index ⌊(p.val:ℝ)*H/d⌋₊ d b u := by
  have h := mul_le_mul_of_nonneg_left hab (zero_le_one.trans hu.1)
  exact Fin.mk_le_mk.mpr (min_le_min le_rfl (Nat.floor_mono (div_le_div_of_nonneg_right h hd.le)))

theorem grid_accuracy {H u v : ℝ} (z : Tilt p) (hz : 0 < nu p z)
    (hu : u ∈ base p) (hv : 0 ≤ v) (hle : v ≤ H) :
    let k := grid_index ⌊(p.val:ℝ)*H/nu p z⌋₊ (nu p z) v u
    nu p (z^k.val) ≤ u*v ∧ u*v < nu p (z^k.val) + nu p z := by
  have h0 : 0 ≤ u := zero_le_one.trans hu.1
  have h1 := mul_le_mul hu.2.le hle hv (h0.trans hu.2.le)
  have h2 := Nat.floor_mono (div_le_div_of_nonneg_right h1 hz.le)
  dsimp only [grid_index]
  rw [min_eq_right h2,grid_power]
  refine ⟨(le_div_iff₀ hz).mp (Nat.floor_le (div_nonneg (mul_nonneg h0 hv) hz.le)),?_⟩
  simpa only [add_mul,one_mul] using
    (div_lt_iff₀ hz).mp (Nat.lt_floor_add_one (u*v/nu p z))

end
end Erdos366.Cells
