import Q18ValAdjust

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

/-- Multiply just the receiving row in the integral presentation. -/
def enlarge {b : ι → Fin m → E} [DecidableEq ι] (B : Clearing p b) (i : ι)
    (w : 𝓞 E) (hw : (w : E) ≠ 0) : Clearing p b where
  scale j := if j = i then B.scale i * (w : E) else B.scale j
  ne j := by
    split
    · exact mul_ne_zero (B.ne i) hw
    · exact B.ne j
  lift j := if j = i then fun k => B.lift i k * (prism p).const E w else B.lift j
  rep j k := by
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl,mul_right_comm]
      exact (B.rep i k).mul_const w
    · rw [ite_eq_right h,ite_eq_right h]
      exact B.rep j k

variable [IsGalois ℚ E] [Fintype ι] [DecidableEq ι] (τ : ι → Layer.Slot p E)
    (q : ι → ℕ) (F : Coordinates p E m) (u : Fin m → Tilt p)
    {b : ι → Fin m → E} (B : Clearing p b) (i : ι)

theorem enlarge_adjusted (hu : ∀ j, u j ≠ 0) (hb : Independent τ b)
    (w : 𝓞 E) (hw : (w : E) ≠ 0) :
    adjusted τ q F u (enlarge B i w hw) = adjusted τ q F u B := by
  let d : ι → E := fun j => if j = i then 1 else 0
  let z : ι → 𝓞 E := fun j => if j = i then w else 0
  have ht (j) (hj : τ j ≠ τ i) : d j = 0 := ite_eq_right (fun h => hj (congrArg τ h))
  have hq (j) (hj : q j < q i) : d j = 0 :=
    ite_eq_right (fun h => (ne_of_lt hj) (congrArg q h))
  have hz (j) : (enlarge B i w hw).scale i * d j = (z j : E) * B.scale j := by
    by_cases h : j = i
    · subst j
      simp [enlarge,d,z,mul_comm]
    simp [enlarge,d,z,h]
  have hs (j) (hj : j ≠ i) : (enlarge B i w hw).scale j = B.scale j := ite_eq_right hj
  have hi : b i = ∑ j, d j • b j := by
    rw [Finset.sum_eq_single i]
    · simp [d]
    · intro j _ hj
      simp [d,hj]
    · simp
  rw [adjusted_integral τ q F u B (enlarge B i w hw) i d hu hb hb (by simp [d])
    hq ht (fun _ _ => rfl) hi hs z hz]
  simp [charge,d]

end
end Erdos366.Flag
