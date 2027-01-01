import TwelveSupport
import TwelveBound

namespace Global366.Twelve
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset Real NumberField Polynomial IntermediateField Module
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {E : Type} [Field E] [NumberField E] {Z u : E} {a : ℕ} {p : Nat.Primes}

theorem single_log_lower {j k : ℕ} (ha : 0<a) (h : a^j ≤ Cost.singleProduct a ^ k) :
    (j:ℝ) * log a ≤ (k:ℝ) * log (Cost.singleProduct a) := by
  have hp := log_le_log (by positivity : (0:ℝ) < (a:ℝ)^j)
    (by exact_mod_cast h : (a:ℝ)^j ≤ (Cost.singleProduct a:ℝ)^k)
  rwa [log_pow,log_pow] at hp

theorem log_size {j k : ℕ} (h : 2^j ≤ a^k) :
    (j:ℝ) * log 2 ≤ (k:ℝ) * log a := by
  have hp := log_le_log (by positivity : (0:ℝ) < (2:ℝ)^j)
    (by exact_mod_cast h : (2:ℝ)^j ≤ (a:ℝ)^k)
  rwa [log_pow,log_pow] at hp

theorem powers_25 (ha : 2^60 ≤ a) (hc : a^8 ≤ Cost.singleProduct a ^ 25) :
    majorant a < -0.02 := by
  have hi := single_log_lower (by omega) hc
  have hj := log_size (j:=60) (k:=1) (a:=a) (by simpa using ha)
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at hi hj
  unfold majorant
  linarith only [hi,hj,Real.log_two_gt_d9,coarse_log ha]

theorem powers_16 (ha : 2^125 ≤ a^2) (hc : a^5 ≤ Cost.singleProduct a ^ 16) :
    majorant a < -0.02 := by
  have hl : 2^60 ≤ a := by
    by_contra! h
    have hb := Nat.pow_le_pow_left h.le 2
    omega
  have hi := single_log_lower (by omega) hc
  have hj := log_size ha
  norm_num only [Nat.cast_ofNat] at hi hj
  unfold majorant
  linarith only [hi,hj,Real.log_two_gt_d9,coarse_log hl]

theorem fourth_log (ha : 0<a) (hc : a ≤ Cost.singleProduct a ^ 4) :
    log a ≤ 4 * log (Cost.singleProduct a) := by
  simpa using (single_log_lower (j:=1) (k:=4) ha (by simpa using hc))

theorem fourth_large (ha : 2^99 ≤ a) (hc : a ≤ Cost.singleProduct a ^ 4) :
    majorant a < -0.005 := by
  have hj := log_size (j:=99) (k:=1) (a:=a) (by simpa using ha)
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at hj
  have hl : 2^60 ≤ a := by omega
  unfold majorant
  linarith only [hj,fourth_log (by omega) hc,Real.log_two_gt_d9,coarse_log hl]

theorem fourth_supported (ha : 2^125 < a^2) (hc : a ≤ Cost.singleProduct a ^ 4)
    (hr : 2^220 * supported (arithSet a) a < a^5) :
    majorant a < -0.005 := by
  have hp : 0 < a := Nat.pos_of_ne_zero (fun h => by subst a; norm_num at ha)
  have hu := supported_pos (arithSet a) a
  have hl := log_lt_log (by positivity : (0:ℝ) < (2:ℝ)^220 * supported (arithSet a) a)
    (by exact_mod_cast hr : (2:ℝ)^220 * supported (arithSet a) a < (a:ℝ)^5)
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow] at hl
  have hj := log_size ha.le
  norm_num only [Nat.cast_ofNat] at hl hj
  unfold majorant
  linarith only [hl,hj,fourth_log hp hc,Real.log_two_gt_d9]

/-- The entire unverified residue input is confined to the indicated finite interval. -/
def SmallSupport : Prop :=
  ∀ a : ℕ, Nat.Full 3 a → 2^125 < a^2 → a < 2^99 →
    2^220 * supported (arithSet a) a < a^5

theorem fourth (hr : SmallSupport) (h3 : Nat.Full 3 a) (ha : 2^125 < a^2)
    (hc : a ≤ Cost.singleProduct a ^ 4) : majorant a < -0.005 := by
  rcases le_or_gt (2^99) a with h|h
  · exact fourth_large h hc
  · exact fourth_supported ha hc (hr a h3 ha h)

variable {T : Family E}

theorem fourth_gain (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (ho : Off (arithSet a) (1-u) (Z-Z^2*u))
    (ht : admissible (arithSet a) (1-u) (Z-Z^2*u) T)
    (hr : SmallSupport) (h3 : Nat.Full 3 a) (h : 2^125 < a^2)
    (hc : a ≤ Cost.singleProduct a ^ 4) :
    gain (arithSet a) T + 0.005 < Target (1-u) (Z-Z^2*u) (arithSet a) := by
  linarith only [finite_error ha hz hu hn ho ht,fourth hr h3 h hc]

#check powers_16
#check fourth_large
#check fourth_gain

end
end Global366.Twelve
open Global366.Twelve
#print axioms single_log_lower
#print axioms log_size
#print axioms powers_25
#print axioms powers_16
#print axioms fourth_log
#print axioms fourth_large
#print axioms fourth_supported
#print axioms SmallSupport
#print axioms fourth
#print axioms fourth_gain
