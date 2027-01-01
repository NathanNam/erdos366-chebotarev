import L62Along
import L62Natural
import L62Laws

noncomputable section
namespace Global366.Jet.L62
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable (p : Nat.Primes)

variable {M : Type} [AddCommGroup M] [Module (prism p).A M]

/-- The sum over the original steps in natural log units. -/
def charge {M : Type} [AddCommGroup M] [Module (prism p).A M] : Flag (prism p) M → ℝ
  | @Flag.zero _ _ _ _ _ _ => 0
  | @Flag.step _ _ _ _ P _ _ _ _ _ _ _ _ _ _ _ prior _ _ =>
      charge prior + lam p P

theorem charge_eq (σ : Flag (prism p) M) :
    charge p σ = Flag.total (prism p) σ * Real.log p.val := by
  induction σ with
  | zero => simp [charge, Flag.total]
  | step f g hf he hg prior hp hfp ih => rw [charge, ih, Flag.total, add_mul, lam]

theorem series_of_refined {z : Tilt p} (hz : z ≠ 0)
    (h : Refined (prism p) M (length (prism p) M))
    (kill : ∀ x : M, bracket p z • x = 0) :
    NaturalSeries p (nu p z) M (lam p M) := by
  rw [nu_eq, val0_bracket, lam]
  exact natural_of_valued p (valued_of_positive p
    (positive_of_refined (prism p) h (bracket_mem p z) (bracket_ne_zero p hz) kill))

theorem along {z : Tilt p} (hz : z ≠ 0) (σ : Flag (prism p) M)
    (kill : ∀ x : M, bracket p z • x = 0) :
    charge p σ = lam p M ∧
    Flag.Each (prism p) (fun P _ _ => NaturalSeries p (nu p z) P (lam p P)) σ := by
  constructor
  · have h := (Flag.compare (prism p) (bracket_mem p z) (bracket_ne_zero p hz) σ kill).1
    rw [charge_eq, lam, (refined_sized (prism p) h).eq_length (prism p)]
  · induction σ with
    | zero => trivial
    | @step U N P _ _ _ _ _ _ f g hf he hg prior hp hfp ih =>
      have hu (u : U) : bracket p z • u = 0 := hf (by rw [map_smul,kill,map_zero])
      have hq (v : P) : bracket p z • v = 0 := by
        obtain ⟨y,rfl⟩ := hg v
        rw [← map_smul, kill, map_zero]
      exact ⟨ih hu, series_of_refined p hz
        (piece_refined (prism p) (bracket_mem p z) (bracket_ne_zero p hz) hp hq hfp) hq⟩

theorem log_pos : 0 < Real.log p.val :=
  Real.log_pos (show (1 : ℝ) < p.val by exact_mod_cast p.prop.one_lt)

theorem annihilator (h : Refined (prism p) M (length (prism p) M)) :
    (∃ w : Tilt p, w ≠ 0 ∧ nu p w = lam p M) ∧
    ∀ w : Tilt p, w ≠ 0 → nu p w = lam p M → ∀ m : M, bracket p w • m = 0 := by
  constructor
  · obtain ⟨t,ht,hn,he,_⟩ := refined_witness (prism p) h
    have hz : reduction p t ≠ 0 := by
      intro e
      apply hn
      exact (bracket_reduction p t ht).symm.trans (by rw [e, bracket_zero])
    exact ⟨reduction p t, hz, by rw [nu_eq, val0_bracket, bracket_reduction p t ht, he, lam]⟩
  · intro w _ hw
    rw [nu_eq, val0_bracket, lam] at hw
    exact refined_kill (prism p) h (bracket_mem p w)
      (le_of_eq (mul_right_cancel₀ (log_pos p).ne' hw).symm)

end Global366.Jet.L62
