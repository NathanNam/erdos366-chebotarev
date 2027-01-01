import Q18ValMove

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

/-- Choose row multipliers and lifts independently. -/
def mix [DecidableEq ι] {b : ι → Fin m → E} (B C : Clearing p b)
    (s : Finset ι) : Clearing p b where
  scale j := if j ∈ s then C.scale j else B.scale j
  ne j := by
    split
    · exact C.ne j
    · exact B.ne j
  lift j := if j ∈ s then C.lift j else B.lift j
  rep j k := by
    split
    · exact C.rep j k
    · exact B.rep j k

variable [IsGalois ℚ E] [Fintype ι] [DecidableEq ι] (τ : ι → Layer.Slot p E)
    (q : ι → ℕ) (F : Coordinates p E m) (u : Fin m → Tilt p)
    (hu : ∀ j, u j ≠ 0) (b : ι → Fin m → E) (hb : Independent τ b)
include hu hb

theorem same_off (B C : Clearing p b) (i : ι)
    (hs : ∀ j, j ≠ i → C.scale j = B.scale j) :
    adjusted τ q F u C = adjusted τ q F u B := by
  let d : ι → E := fun j => if j = i then 1 else 0
  have ht (j) (hj : τ j ≠ τ i) : d j = 0 := ite_eq_right (fun h => hj (congrArg τ h))
  have hq (j) (hj : q j < q i) : d j = 0 :=
    ite_eq_right (fun h => (ne_of_lt hj) (congrArg q h))
  have hi : b i = ∑ j, d j • b j := by
    rw [Finset.sum_eq_single i]
    · simp [d]
    · intro j _ hj
      simp [d,hj]
    · simp
  rw [adjusted_move τ q F u B C i d hu hb hb (by simp [d]) hq ht (fun _ _ => rfl) hi hs]
  simp [charge,d]

/-- No dependence on the choice of nonzero multipliers or their integral
representatives. No compatibility between the multipliers is required. -/
theorem adjusted_eq (B C : Clearing p b) :
    adjusted τ q F u C = adjusted τ q F u B := by
  have hmix (s : Finset ι) :
      adjusted τ q F u (mix B C s) = adjusted τ q F u B := by
    induction s using Finset.induction_on with
    | empty => simp [adjusted,mix]
    | @insert i s _ ih =>
      refine Eq.trans (same_off τ q F u hu b hb (mix B C s) (mix B C (insert i s)) i ?_) ih
      intro j hj
      simp [mix,hj]
  simpa [adjusted,mix] using hmix Finset.univ

theorem clear_rows (B : Clearing p b) :
    volume τ q F u b = colength τ (corrected B.lift F u) q -
      ∑ i, (q i : ℝ) * ((p.val:ℝ)^(-(τ i).1) * (-Real.log ‖(τ i).2 (B.scale i)‖)) :=
  adjusted_eq τ q F u hu b hb B (standard p b)

theorem integral_volume (a : ι → Fin m → (prism p).R E)
    (ha : ∀ i k, Represents p (b i k) (a i k)) :
    volume τ q F u b = colength τ (corrected a F u) q := by
  let B : Clearing p b := ⟨fun _ => 1,fun _ => one_ne_zero,a,
    fun i k => by simpa only [one_mul] using ha i k⟩
  rw [clear_rows τ q F u hu b hb B]
  simp [B]

end
end Erdos366.Flag
