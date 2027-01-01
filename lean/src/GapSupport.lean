import FinishJoint

/-! Arithmetic and rounding for a fixed potential pair, independent of the scan. -/
namespace Global366.Review
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset Weighted93 Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1100
variable {E : Type} [Field E] [NumberField E]
variable {a n : ℕ} {x y Z u : E} {T : Family E} {S : Finset Nat.Primes}

/-- The actual logarithmic weight, without taking the floor of its bit length. -/
def tolerance (a : ℕ) : ℝ :=
  (2/3) * (Weighted93.slope * log (weight a) / 2 -
    (0.59375 * log 2 + 1.1 * log 3) + 0.63375)

def margin (a : ℕ) := tolerance a - 0.05134501 - tail200 a

theorem above (h3 : Nat.Full 3 a) (hw : 2^200 ≤ weight a) (ha : 0<a) :
    2^125 < a^2 ∧ 2^60 ≤ a := by
  obtain ⟨x,y,z,hx,hy,hz,_,he,hw'⟩ := cube_full_factors ha h3
  have hid : weight a^5 * (x^2*y)^9 = a^16 := by rw [hw',he]; ring
  have hle : (2^125:ℕ)^8 ≤ (a^2)^8 := by
    rw [← pow_mul,← pow_mul,show 125*8=200*5 by decide,pow_mul,show 2*8=16 by decide,← hid]
    exact (Nat.pow_le_pow_left hw 5).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hsmall : 6521908912666391106 < a := by
    by_contra! h
    exact ((Nat.pow_le_pow_left (Nat.pow_le_pow_left h 2) 8).trans_lt
      (by decide : ((6521908912666391106:ℕ)^2)^8 < (2^125)^8)).not_ge hle
  exact ⟨lt_of_lt_of_le (by decide : (2:ℕ)^125 < 6521908912666391107^2)
    (Nat.pow_le_pow_left hsmall 2),by omega⟩

theorem margin_pos (ha : 0<a) (hw : 2^200 ≤ weight a) : 0.00007069 < margin a := by
  have h1 := log_le_log (by positivity : (0:ℝ)<2^200)
    (by exact_mod_cast hw : (2:ℝ)^200 ≤ weight a)
  have h2 := log_le_log (by positivity : (0:ℝ)<(a:ℝ)^2)
    (by exact_mod_cast square_le_weight ha : (a:ℝ)^2 ≤ weight a)
  rw [log_pow] at h1 h2
  push_cast at h1 h2
  have h := bitTolerance_200
  unfold bitTolerance Weighted93.slope Weighted93.rate at h
  push_cast at h
  unfold margin tolerance tail200 Weighted93.slope Weighted93.rate
  rcases le_total 0 (0.0102*(log a - 100*log 2)) with hc|hc
  · rw [max_eq_right hc]
    linarith only [h,h2,hc]
  · rw [max_eq_left hc]
    linarith only [h,h1]

/-- Adapted from BoxReduction.box_control_delta with the same mesh and
    a tighter rational bound for 1.36 * 266 / 2^20. -/
theorem rounding_bound {d : ℝ} (hd0 : 0 ≤ d) (hn : Nonrational x y) (ho : Off S x y) (ht : admissible S x y T)
    (hl : ∑ p ∈ S, Real.log p.val ≤ 266)
    (hd : Module.finrank ℚ E ≤ 10368) (hh : projective x y ≤ 15)
    (hb : boxSum S x y ≤ Target x y S + d) :
    gain S T ≤ Target x y S + d + 0.000345002 := by
  obtain ⟨U,hu,hg⟩ := grid_approx_numeric hn ht mesh (by decide)
  have ha : admissible S x y U := fun p hp v => (hu p hp v).1
  have hp : ∀ p ∈ S, ∀ v, permitted (U p v) := fun p h v => (hu p h v).2.1
  have he : gain S T ≤ gain S U + 0.000345002 := by
    refine hg.trans (add_le_add le_rfl ?_)
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1.36 / (mesh:ℝ))).trans ?_
    norm_num [mesh]
  by_cases hf : gain S U ≤ Target x y S
  · linarith only [he,hf,hd0]
  have bound := spent_bound hn ho ha hp hh (lt_of_not_ge hf)
  have hu' : BoxFamily S x y U := by
    intro q hq v
    obtain ⟨fit,perm,ord,k,e⟩ := hu q hq v
    have hk := weight_bound ha hd bound hq v
    rw [e,div_lt_iff₀ (by norm_num [mesh] : 0 < (mesh:ℝ))] at hk
    refine ⟨fit,perm,ord,k,?_,e⟩
    rw [mesh, Nat.cast_pow,Nat.cast_ofNat,← pow_add] at hk
    exact_mod_cast hk
  obtain ⟨V,_,hv,hmax⟩ := grid_maximum hn S
  linarith only [he,hmax U hu',hv,hb]

end
end Global366.Review

#print axioms Global366.Review.above
#print axioms Global366.Review.margin_pos
#print axioms Global366.Review.rounding_bound
