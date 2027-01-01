import DegreeContactSupport

/-! Split the form-seven exceptions by the side divisible by the
prime. In particular a divisor of the powerful predecessor cannot
be 3 at a place with positive form-seven contact. -/
namespace Global366
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset Real NumberField
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def sevenA : Finset ℕ := {2,3,5,67,643}
def sevenB : Finset ℕ := {2,11,2989634281}

variable {R : Type} [CommRing R] [IsDomain R] {p : Nat.Primes} {t : R}

private theorem residue_sides (hp : ∀ n : ℕ, (n:R) = 0 ↔ p.val ∣ n) {a b : ℕ}
    (hadj : b+1=a) (hq : sevenForm t = 0)
    (he : (t^2-1)*(t^2-9)^3 + 64*(a:R)*t^6 = 0) :
    (p.val ∣ a → p.val ∈ sevenA) ∧ (p.val ∣ b → p.val ∈ sevenB) := by
  unfold sevenForm at hq
  constructor
  · intro ha'
    have ha : (t^2-1)*(t^2-9)^3 = 0 := by simpa [(hp a).mpr ha'] using he
    by_contra hn
    have non (n : ℕ) (h : Nat.Prime n) (hm : n ∈ sevenA) : (n:R) ≠ 0 := by
      intro hz
      exact hn ((Nat.prime_dvd_prime_iff_eq p.prop h).mp ((hp n).mp hz) ▸ hm)
    have h2 : (2:R) ≠ 0 := by simpa using non 2 (by decide) (by decide)
    have h3 : (3:R) ≠ 0 := by simpa using non 3 (by decide) (by decide)
    have h5 : (5:R) ≠ 0 := by simpa using non 5 (by decide) (by decide)
    have h67 : (67:R) ≠ 0 := by simpa using non 67 (by decide) (by decide)
    have h643 : (643:R) ≠ 0 := by simpa using non 643 (by decide +kernel) (by decide +kernel)
    have hprod : (t-1)*(t+1)*((t-3)*(t+3))^3 = 0 := by linear_combination ha
    simp only [mul_eq_zero,pow_eq_zero_iff (by decide : 3 ≠ 0)] at hprod
    rcases hprod with (h|h)|(h|h)
    · apply mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 5 h3)
      linear_combination hq+(-343*t-629)*h
    · apply mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 2 h5)
      linear_combination hq+(57-343*t)*h
    · apply mul_ne_zero (pow_ne_zero 6 h2) h67
      linear_combination hq+(-343*t-1315)*h
    · apply mul_ne_zero (pow_ne_zero 2 h2) h643
      linear_combination hq+(743-343*t)*h
  · intro hb'
    have hb : t^4+18*t^2-27=0 := by
      rw [← hadj,Nat.cast_add,(hp b).mpr hb',zero_add,Nat.cast_one] at he
      apply (sq_eq_zero_iff).mp
      linear_combination he
    by_contra hn
    have non (n : ℕ) (h : Nat.Prime n) (hm : n ∈ sevenB) : (n:R) ≠ 0 := by
      intro hz
      exact hn ((Nat.prime_dvd_prime_iff_eq p.prop h).mp ((hp n).mp hz) ▸ hm)
    have h2 : (2:R) ≠ 0 := by simpa using non 2 (by decide) (by decide)
    have h11 : (11:R) ≠ 0 := by simpa using non 11 (by decide) (by decide)
    have hbig : (2989634281:R) ≠ 0 := by
      simpa using non 2989634281 last_exception_prime (by decide)
    apply mul_ne_zero (mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 2 h11)) hbig
    linear_combination (-561755480*t^3 + 1803614736*t^2 - 11053731832*t + 31447019296)*hq
      + (192682129640*t - 457977787168)*hb

variable {E : Type} [Field E] [NumberField E] {Z u : E} {a b : ℕ} {f : Flag}

theorem seven_contact_sides (hadj : b+1=a)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (v : PPlace E p.val) (hf : f.form = 7)
    (ht : 0 < contactAt f p v (1-u) (Z-Z^2*u)) :
    (p.val ∣ a → p.val ∈ sevenA) ∧ (p.val ∣ b → p.val ∈ sevenB) := by
  have hZ : IsIntegral ℤ Z := by
    refine ⟨Polynomial.X^2 + Polynomial.X + 1,?_,?_⟩
    · monicity!
    · simpa using hz
  have hU := cover_integral hu
  let z : 𝓞 E := ⟨Z,hZ⟩
  let w : 𝓞 E := ⟨u,hU⟩
  let ι := algebraMap (𝓞 E) E
  have iz : ι z = Z := rfl
  have iw : ι w = u := rfl
  have hz' : z^2+z+1=0 := by
    apply Subtype.ext
    change ι (z^2+z+1) = ι 0
    rw [map_add,map_add,map_pow,map_one,map_zero,iz,hz]
  have hw : ((w^3)^2-1)*((w^3)^2-9)^3+64*a*(w^3)^6=0 := by
    apply Subtype.ext
    change ι (((w^3)^2-1)*((w^3)^2-9)^3+64*a*(w^3)^6) = ι 0
    simpa [iw,← pow_mul,map_ofNat,FullPoly] using hu
  have hh : logSize p v (1-u) (Z-Z^2*u) ≤ 0 := by
    have hX := (FinPlace.isIntegral_iff _).mp ((isIntegral_one : IsIntegral ℤ (1:E)).sub hU)
    have hY := (FinPlace.isIntegral_iff _).mp (hZ.sub ((hZ.pow 2).mul hU))
    exact log_nonpos (le_max_of_le_left (v.val.abv.nonneg _)) (max_le (hX _) (hY _))
  have hd : sevenDet z w (f.i,f.j) ∈ v.val.asIdeal := by
    rw [← v.val.abv_lt_one_iff]
    have he : ι (sevenDet z w (f.i,f.j)) = (f.i:E)*(Z-Z^2*u)-f.j*(1-u) := by
      simp [sevenDet,iz,iw]
    change v.val.abv (ι (sevenDet z w (f.i,f.j))) < 1
    rw [he]
    by_contra! big
    unfold contactAt at ht
    exact (sub_nonpos.mpr (hh.trans (log_nonneg big))).not_gt ht
  let R := 𝓞 E ⧸ v.val.asIdeal
  let ρ : 𝓞 E →+* R := Ideal.Quotient.mk v.val.asIdeal
  have hρ (n : ℕ) : (n:R) = 0 ↔ p.val ∣ n := by
    rw [← map_natCast ρ]
    change Ideal.Quotient.mk v.val.asIdeal (n:𝓞 E) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem,v.val.natCast_mem,v.property]
  have h0 : ρ (sevenDet z w (f.i,f.j)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hd
  have h1 : (ρ z)^2+ρ z+1=0 := by simpa using congrArg ρ hz'
  have h2 : sevenDet (ρ z) (ρ w) (f.i,f.j) = 0 := by simpa [sevenDet] using h0
  exact residue_sides hρ hadj (seven_zero h1 hf h2) (by simpa [map_ofNat] using congrArg ρ hw)

theorem seven_gain_sides (hadj : b+1=a)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u)) (v : PPlace E p.val) {t : Test p}
    (ht : Fits t (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u))) (hf : t.f.form=7)
    (hg : Cprime p < net t) :
    (p.val ∣ a → p.val ∈ sevenA) ∧ (p.val ∣ b → p.val ∈ sevenB) := by
  apply seven_contact_sides hadj hz hu v hf
  have hm := local_mixed hn ht t.f (show sameLine t.f t.f from mul_comm _ _)
  exact pos_of_mul_pos_right (by linarith only [hg,hm] :
    0 < rate t.f * contactAt t.f p v (1-u) (Z-Z^2*u)) (rate_pos t.f).le

end
end Global366
#print axioms Global366.seven_contact_sides
#print axioms Global366.seven_gain_sides
