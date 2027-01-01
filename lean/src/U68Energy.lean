import U68Separate

namespace Erdos366.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open Global366 Global366.SymStep Global366.Jet
open Global366.Jet.L63 Global366.Jet.L62 OAI.NumberTheory.Beal.Jets NumberField
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {s t : ℤ} {g h : Fontaine.Branch p K}

variable {u v w : Tilt p} {j k : ℕ}

/-- Natural units, divided by the scale of the evaluating slot. -/
def contact (s : ℤ) (g : Fontaine.Branch p K) (t : ℤ) (h : Fontaine.Branch p K) : ℝ :=
  -Real.log ‖(actual t h).e (actual s g).ξ‖ / (p.val:ℝ)^t

def slotJet (s : ℤ) (g : Fontaine.Branch p K) (u : Tilt p) (j : ℕ) : Ideal ((prism p).R K) :=
  jet (actual s g) (cutoff p ((prism p).R K) u) j

theorem contact_symm : contact s g t h = contact t h s g := by
  obtain ⟨b,hb,_,_,he⟩ := cut_lift (actual t h) (actual s g).ξ
  have hr := reverse_contact (actual s g) (actual t h) hb he
  rw [contact,contact,← he,← hr,(actual s g).incl,(actual t h).incl]
  have key (a : ℤ) :
      -Real.log ‖evalA (prism p) a b‖ / (p.val:ℝ)^a =
        ord p ((prism p).θ b) * Real.log p.val := by
    rw [div_eq_iff (scale_pos p a).ne',mul_right_comm, mul_comm (ord _ _),
      ← shift_order _ _ hb,ord,div_mul_cancel₀ _ (log_pos p).ne']
  exact (key t).trans (key s).symm

theorem cut_log (t : ℤ) (h : Fontaine.Branch p K) (v : Tilt p) :
    -Real.log ‖(actual t h).e (cutoff p ((prism p).R K) v)‖ = (p.val:ℝ)^t * nu p v := by
  rw [cutoff,(actual t h).incl]
  exact shift_log p t v

theorem cut_positive (t : ℤ) (h : Fontaine.Branch p K) (hv : v ≠ 0) :
    0 < ‖(actual t h).e (cutoff p ((prism p).R K) v)‖ :=
  norm_pos_iff.mpr (cut_ne (actual t h) (bracket_mem p v) (bracket_ne_zero p hv))

theorem compare_cut (t : ℤ) (h : Fontaine.Branch p K) (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖(actual t h).e (cutoff p ((prism p).R K) u)‖ ≤ ‖(actual t h).e (cutoff p ((prism p).R K) v)‖ ↔
    nu p v ≤ nu p u := by
  rw [← Real.log_le_log_iff (cut_positive t h hu) (cut_positive t h hv),
    ← neg_le_neg_iff,cut_log,cut_log,mul_le_mul_iff_right₀ (scale_pos p t)]

theorem compare_power (hne : (s,g) ≠ (t,h)) (hv : v ≠ 0) (r : ℕ) :
    ‖(actual t h).e (actual s g).ξ‖^r ≤ ‖(actual t h).e (cutoff p ((prism p).R K) v)‖ ↔
      nu p v ≤ (r:ℝ)*contact s g t h := by
  have hp := norm_pos_iff.mpr (distinct hne)
  rw [← Real.log_le_log_iff (pow_pos hp r) (cut_positive t h hv),
    ← neg_le_neg_iff,cut_log,Real.log_pow,contact,← mul_div_assoc,
    le_div_iff₀ (scale_pos p t),mul_comm (nu p v),mul_neg]

end
end Erdos366.Jets
