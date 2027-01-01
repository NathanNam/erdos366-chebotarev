import AA19Grid

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets Erdos366.Cyclic
open scoped Classical
variable {p : Nat.Primes} {β : Type} {m : ℕ}

/-- Round all energies down on one grid. The index bound is chosen before
any color or piece, and the tap order holds even on empty pieces. -/
theorem grid_ordered (A : Family p β) (w : Fin m → ℝ) (H : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hH : 0 < H) (hle : ∀ j, w j ≤ H) (ε : ℝ) (hε : 0 < ε) :
    ∃ (γ : Type) (_ : Fintype γ) (c : ℝ → γ),
      (∀ y, MeasurableSet {u | c u = y}) ∧
      ∃ (t : Cell A true γ → Fin m → Tilt p) (x : Cell A true γ → Tilt p),
        (∀ i, x i ≠ 0) ∧ (∀ i j, t i j ≠ 0) ∧
        (∀ i, nu p (x i) ≤ (p.val:ℝ)*H) ∧
        (∀ i j, nu p (t i j) ≤ nu p (x i)) ∧
        (∀ i j k, w j ≤ w k → nu p (t i j) ≤ nu p (t i k)) ∧
        (∀ i u, u ∈ piece c i →
          nu p (x i) ≤ u*H ∧ u*H ≤ nu p (x i) + ε ∧
          ∀ j, nu p (t i j) ≤ u*w j ∧ u*w j ≤ nu p (t i j) + ε) := by
  obtain ⟨z,hz,he⟩ := Erdos366.Flag.energy_dense p (ε/2) ε (by linarith) (by linarith)
  have hd : 0 < nu p z.val := (show 0 < ε/2 by linarith).trans hz
  let N := ⌊(p.val:ℝ)*H/nu p z.val⌋₊
  let γ := Option (Fin m) → Fin (N+1)
  let v : Option (Fin m) → ℝ := fun j => Option.elim j H w
  let c : ℝ → γ := fun u j => grid_index N (nu p z.val) (v j) u
  choose r hr hc using fun i : Cell A true γ => grid_sample c i
  let T := fun (i : Cell A true γ) (j : Option (Fin m)) => z.val ^ (c (r i) j).val
  have hm (i : Cell A true γ) (j k : Option (Fin m)) (hjk : v j ≤ v k) :
      nu p (T i j) ≤ nu p (T i k) := by
    have h : (c (r i) j).val ≤ (c (r i) k).val :=
      grid_mono (H := H) hd (hr i) hjk
    dsimp only [T]
    rw [grid_power,grid_power]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hd.le
  refine ⟨γ,inferInstance,c,grid_measurable N (nu p z.val) v,
    (fun i j => T i (some j)),(fun i => T i none),
    (fun _ => pow_ne_zero _ z.property),(fun _ _ => pow_ne_zero _ z.property),?_,
    (fun i j => hm i (some j) none (hle j)),
    (fun i j k hjk => hm i (some j) (some k) hjk),?_⟩
  · intro i
    exact (grid_accuracy z.val hd (hr i) hH.le le_rfl).1.trans
      (mul_le_mul_of_nonneg_right (hr i).2.le hH.le)
  · intro i u hu
    have hb (j : Option (Fin m)) (hv : 0 ≤ v j) (hvH : v j ≤ H) :
        nu p (T i j) ≤ u*v j ∧ u*v j ≤ nu p (T i j) + ε := by
      dsimp only [T]
      rw [hc i u hu]
      obtain ⟨h₁,h₂⟩ := grid_accuracy z.val hd hu.1.1 hv hvH
      exact ⟨h₁,h₂.le.trans (add_le_add_right he.le _)⟩
    exact ⟨(hb none hH.le le_rfl).1,(hb none hH.le le_rfl).2,
      fun j => hb (some j) (hw j) (hle j)⟩

/-- A measurable finite coloring realizing the prescribed master and tap
energies to within any positive tolerance on every piece. -/
theorem grid_exists (A : Family p β) (w : Fin m → ℝ) (H : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hH : 0 < H) (hle : ∀ j, w j ≤ H) (ε : ℝ) (hε : 0 < ε) :
    ∃ (γ : Type) (_ : Fintype γ) (c : ℝ → γ),
      (∀ y, MeasurableSet {u | c u = y}) ∧
      ∃ (t : Cell A true γ → Fin m → Tilt p) (x : Cell A true γ → Tilt p),
        (∀ i, x i ≠ 0) ∧ (∀ i j, t i j ≠ 0) ∧
        (∀ i, nu p (x i) ≤ (p.val:ℝ)*H) ∧
        (∀ i j, nu p (t i j) ≤ nu p (x i)) ∧
        (∀ i u, u ∈ piece c i →
          nu p (x i) ≤ u*H ∧ u*H ≤ nu p (x i) + ε ∧
          ∀ j, nu p (t i j) ≤ u*w j ∧ u*w j ≤ nu p (t i j) + ε) := by
  obtain ⟨γ,hγ,c,hc,t,x,hx,ht,hb,ho,_,ha⟩ := grid_ordered A w H hw hH hle ε hε
  exact ⟨γ,hγ,c,hc,t,x,hx,ht,hb,ho,ha⟩

end
end Erdos366.Cells
