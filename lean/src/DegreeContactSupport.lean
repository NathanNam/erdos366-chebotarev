import DegreeContactMod

/-! A positive determinant contact on a flag of form seven forces a
short list of rational primes inside the arithmetic support. -/
namespace Global366
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset Real NumberField
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {E : Type} [Field E] [NumberField E] {Z u : E} {a b : ℕ}
  {p : Nat.Primes} {f : Flag}

theorem seven_contact (hadj : b+1=a) (hp : p.val ∈ primes a b)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (v : PPlace E p.val) (hf : f.form = 7)
    (ht : 0 < contactAt f p v (1-u) (Z-Z^2*u)) : p.val ∈ sevenExceptions := by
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
  exact seven_reduce hρ hadj hp (seven_zero h1 hf h2) (by simpa [map_ofNat] using congrArg ρ hw)

theorem seven_gain (hadj : b+1=a) (hp : p.val ∈ primes a b)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u)) (v : PPlace E p.val) {t : Test p}
    (ht : Fits t (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u))) (hf : t.f.form=7)
    (hg : Cprime p < net t) : p.val ∈ sevenExceptions := by
  apply seven_contact hadj hp hz hu v hf
  have hm := local_mixed hn ht t.f (show sameLine t.f t.f from mul_comm _ _)
  exact pos_of_mul_pos_right (by linarith only [hg,hm] :
    0 < rate t.f * contactAt t.f p v (1-u) (Z-Z^2*u)) (rate_pos t.f).le

theorem seven_absent (hadj : b+1=a) (hp : p.val ∈ primes a b)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u)) (hf : f.form=7) (he : p.val ∉ sevenExceptions) :
    detAt f (1-u) (Z-Z^2*u) p = 0 := by
  apply sum_eq_zero
  intro v _
  have hh : contactAt f p v (1-u) (Z-Z^2*u) = 0 :=
    le_antisymm (le_of_not_gt (fun h => he (seven_contact hadj hp hz hu v hf h)))
      (contact_nonneg f hn p v)
  exact mul_eq_zero_of_right _ hh

end
end Global366
#print axioms Global366.seven_contact
#print axioms Global366.seven_gain
#print axioms Global366.seven_absent
