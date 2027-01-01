import P18Length

namespace Erdos366.Layer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet

open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}
open Global366.SymStep
variable [IsGalois ℚ E] (τ : ι → Slot p E)
    (L : Col ((prism p).R E) m →ₗ[(prism p).R E] (ι → (prism p).R E))

def valuesAt (k : ι → ℕ) (i : ι) : Set ℝ :=
  {v | ∃ z : OC p, z ∈ readings (parameter τ) (direction τ) L k i ∧
    z ≠ 0 ∧ v = -Real.log ‖(z : ℂ_[p])‖}

theorem least_value (k : ι → ℕ) (i : ι) (z : OC p) (hz : z ≠ 0)
    (he : ∀ a, a ∈ readings (parameter τ) (direction τ) L k i ↔ z ∣ a) :
    IsLeast (valuesAt τ L k i) (-Real.log ‖(z : ℂ_[p])‖) := by
  refine ⟨⟨z,(he _).mpr (dvd_refl _),hz,rfl⟩,?_⟩
  rintro _ ⟨a,ha,ha0,rfl⟩
  apply neg_le_neg
  apply Real.log_le_log (norm_pos_iff.mpr (show (a : ℂ_[p]) ≠ 0 from
    fun h => ha0 (Subtype.ext h)))
  exact OAI.NumberTheory.Transcendence.Arith.Local.dvd_iff_norm_le.mp ((he _).mp ha)

variable [DecidableEq ι]

def tally : (ι → ℕ) → List ι → ℝ
  | _, [] => 0
  | k, i::l => (p.val:ℝ)^(-(τ i).1) * sInf (valuesAt τ L k i) + tally (bump k i) l

variable [Fintype ι]
theorem running_total (hp : ∀ k i, PrincipalRead (parameter τ) (direction τ) L k i)
    (l : List ι) (k q : ι → ℕ) (hq : ∀ j, k j + l.count j = q j) :
    colength τ L q = colength τ L k + tally τ L k l := by
  induction l generalizing k with
  | nil =>
    have h : k = q := funext fun j => by simpa using hq j
    rw [h,tally,add_zero]
  | cons i l ih =>
    have hb (j) : bump k i j + l.count j = q j := by
      have h := hq j
      by_cases hi : j = i
      · subst j
        simp [bump] at h ⊢
        omega
      · simp [bump,hi,Ne.symm hi] at h ⊢
        exact h
    obtain ⟨z,hz,he⟩ := hp k i
    rw [ih _ hb,increment τ L hp k i z hz he,tally,
      (least_value τ L k i z hz he).csInf_eq,add_assoc]

theorem total (hp : ∀ k i, PrincipalRead (parameter τ) (direction τ) L k i)
    (q : ι → ℕ) (l : List ι) (hq : ∀ j, l.count j = q j) :
    colength τ L q = tally τ L 0 l := by
  have e := running_total τ L hp l 0 q (fun j => by simpa using hq j)
  have base : colength τ L 0 = 0 := by
    rw [colength,measured τ L 0 0 (initial τ L),zero_mul]
  rwa [base,zero_add] at e

end
end Erdos366.Layer
