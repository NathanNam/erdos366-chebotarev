import SixResidual

/-! The p-adic average of the logarithm of either translated cube is
determined by the translated octic norm, including at 2 and 3. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Finset Real Polynomial IntermediateField Module
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {u z w : E} {a : ℕ}

def placeMean (p : Nat.Primes) (z : E) :=
  ∑ v : PPlace E p.val, v.place.weight * log (v.val.abv z)

theorem placeMean_eq (p : Nat.Primes) (z : E) :
    placeMean p z = (∑ τ : E →ₐ[ℚ] ℂ_[p], log ‖τ z‖) / (finrank ℚ E : ℝ) := by
  have h := average_atPlace p (fun τ : E →ₐ[ℚ] ℂ_[p] => log ‖τ z‖)
    (fun _ _ hh => congrArg log (hh z))
  simpa only [placeMean,AlgHom.card,norm_atPlace] using h.symm

theorem placeMean_mul (p : Nat.Primes) (hz : z ≠ 0) (hw : w ≠ 0) :
    placeMean p (z*w) = placeMean p z + placeMean p w := by
  unfold placeMean
  rw [← sum_add_distrib]
  exact sum_congr rfl fun v _ => by
    rw [map_mul,log_mul (v.val.abv.pos hz).ne' (v.val.abv.pos hw).ne',mul_add]

theorem placeMean_neg (p : Nat.Primes) (z : E) : placeMean p (-z) = placeMean p z := by
  simp [placeMean_eq]

theorem cost_log_nat (p : Nat.Primes) {m : ℕ} (hm : 0<m) :
    log ‖(m:ℂ_[p])‖ = -(m.factorization p.val:ℝ)*log p.val := by
  rw [valNat p hm,log_rpow (by exact_mod_cast p.prop.pos)]

theorem cost_log_prime (p : Nat.Primes) {q : ℕ} (hq : Nat.Prime q) :
    log ‖(q:ℂ_[p])‖ = -(if p.val=q then 1 else 0)*log p.val := by
  rw [cost_log_nat p hq.pos,hq.factorization]
  by_cases h : p.val=q
  · simp [h]
  · simp [h]

private theorem orbit_shift_data (ha : 2^60 ≤ a) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    {t : ℚ} (ht : t=1 ∨ t= -1) :
    (minpoly ℚ (u^3 + algebraMap ℚ E t)).natDegree = 8 ∧
    (minpoly ℚ (u^3 + algebraMap ℚ E t)).coeff 0 = 64 * (a:ℚ) := by
  have hA : -(a:ℤ) ≤ -(2^60) := neg_le_neg (by exact_mod_cast ha)
  rw [minpoly.add_algebraMap, octic_minpoly hA hu]
  constructor
  · rw [natDegree_comp,natDegree_X_sub_C,mul_one,(Orbit93.monic_P _).natDegree_map _,
      Orbit93.degree_P]
  · rw [coeff_zero_eq_eval_zero,eval_comp]
    rcases ht with rfl|rfl <;> norm_num [Orbit93.P] <;> ring

theorem placeMean_shift (ha : 2^60 ≤ a) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    {t : ℚ} (ht : t=1 ∨ t= -1) (p : Nat.Primes) :
    placeMean p (u^3 + algebraMap ℚ E t) =
      -(((a.factorization p.val:ℝ) + (if p.val=2 then 6 else 0))/8 * log p.val) := by
  let r := u^3 + algebraMap ℚ E t
  have hpos : 0 < a := by omega
  obtain ⟨hd,hc⟩ := orbit_shift_data ha hu ht
  have hm := minpoly.monic (IsIntegral.of_finite ℚ r)
  have he : finrank ℚ E = 8 * finrank ℚ⟮r⟯ E := by
    rw [← finrank_mul_finrank ℚ ℚ⟮r⟯ E,adjoin.finrank (IsIntegral.of_finite ℚ _),hd]
  have hp : (∏ τ : E →ₐ[ℚ] ℂ_[p], ‖τ r‖) =
      (‖(2:ℂ_[p])‖^6*‖(a:ℂ_[p])‖)^finrank ℚ⟮r⟯ E := by
    rw [← norm_prod,← Algebra.norm_eq_prod_embeddings,
      Algebra.norm_eq_prod_roots ℂ_[p] (IsAlgClosed.splits _),norm_pow]
    congr 1
    have hh := (IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic
      (hm.map (algebraMap ℚ ℂ_[p]))
    rw [coeff_map,hc,hm.natDegree_map _,hd] at hh
    norm_num [map_ofNat] at hh
    rw [aroots_def,← hh,norm_mul,show (64:ℂ_[p])=2^6 by norm_num,norm_pow]
  have h2 : 0 < ‖(2:ℂ_[p])‖ := norm_pos_iff.mpr (by norm_num)
  have hA : 0 < ‖(a:ℂ_[p])‖ := norm_pos_iff.mpr (by exact_mod_cast hpos.ne')
  have hn (τ : E →ₐ[ℚ] ℂ_[p]) (_ : τ ∈ univ) : ‖τ r‖ ≠ 0 :=
    (prod_ne_zero_iff.mp (show (∏ τ : E →ₐ[ℚ] ℂ_[p], ‖τ r‖) ≠ 0 by rw [hp]; positivity))
      τ (mem_univ τ)
  have hl := congrArg log hp
  have h2l : log ‖(2:ℂ_[p])‖ = -(if p.val=2 then 1 else 0)*log p.val := by
    simpa using cost_log_prime p Nat.prime_two
  rw [log_prod hn,log_pow,log_mul (by positivity) hA.ne',log_pow,h2l,cost_log_nat p hpos] at hl
  rw [placeMean_eq,div_eq_iff (by exact_mod_cast (finrank_pos (R:=ℚ) (M:=E)).ne'),hl,he]
  push_cast
  split <;> ring

theorem placeMean_discriminant {Z : E} (hz : Z^2+Z+1=0) (p : Nat.Primes) :
    placeMean p ((2*Z+1)^3) = -((if p.val=3 then 3/2 else 0)*log p.val) := by
  have hs : (2*Z+1)^2 = -3 := by linear_combination 4*hz
  have he (τ : E →ₐ[ℚ] ℂ_[p]) : log ‖τ ((2*Z+1)^3)‖ =
      -((if p.val=3 then 3/2 else 0)*log p.val) := by
    have h : ‖τ (2*Z+1)‖^2 = ‖(3:ℂ_[p])‖ := by
      rw [← norm_pow,← map_pow,hs,map_neg,norm_neg,map_ofNat]
    have h3 : log ‖(3:ℂ_[p])‖ = -(if p.val=3 then 1 else 0)*log p.val := by
      simpa using cost_log_prime p Nat.prime_three
    have hl := congrArg log h
    rw [log_pow,h3] at hl
    rw [map_pow,norm_pow,log_pow]
    push_cast at hl ⊢
    split_ifs at hl ⊢ <;> linarith only [hl]
  rw [placeMean_eq]
  simp only [he,sum_const,card_univ,AlgHom.card,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (finrank_pos (R:=ℚ) (M:=E)).ne')

end
end Global366
#print axioms Global366.placeMean_shift
#print axioms Global366.placeMean_discriminant
