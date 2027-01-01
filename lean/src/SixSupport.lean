import DegreeContact
import DegreeStrong

/-! The six shortest determinant contacts vanish away from 6a.
The integral cofactor below clears the power of u in the cover equation. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {Z u : E} {a b : ℕ} {p : Nat.Primes}

theorem six_factor (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) :
    let d := detValue (1-u) (Z-Z^2*u)
    (d (0,1) * d (1,0) * d (1,-1)) * (d (1,-2) * d (1,1) * d (2,-1)) *
      ((2*Z+1)^3 * (3/u^3)^6 * (u^6-9)^3) = -(2^6 * (a:E) * 3^9) := by
  have hn : u ≠ 0 := by intro h; norm_num [h,FullPoly] at hu
  have he : (2*Z+1)^6 = -27 := by
    rw [show 6=2*3 by decide,pow_mul,show (2*Z+1)^2 = -3 by linear_combination 4*hz]
    norm_num
  dsimp only
  rw [det_one_product hz,det_three_product hz]
  have h : (u^6-1)*(u^6-9)^3 = -64*(a:E)*u^18 := by
    unfold FullPoly at hu
    push_cast at hu
    linear_combination hu
  calc
    _ = -((u^6-1)*(u^6-9)^3) * (2*Z+1)^6 * (3/u^3)^6 := by ring
    _ = _ := by rw [he,h]; field_simp; ring

private theorem unit_parts (q : PPlace E p.val) {x y : E}
    (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (he : q.val.abv (x*y) = 1) : q.val.abv x = 1 ∧ q.val.abv y = 1 := by
  rw [map_mul] at he
  have hx' := (FinPlace.isIntegral_iff _).mp hx q.val
  have hy' := (FinPlace.isIntegral_iff _).mp hy q.val
  exact ⟨le_antisymm hx' (he ▸ mul_le_of_le_one_right (q.val.abv.nonneg _) hy'),
    le_antisymm hy' (he ▸ mul_le_of_le_one_left (q.val.abv.nonneg _) hx')⟩

private theorem unit_nat (q : PPlace E p.val) {m : ℕ} (hm : 0<m) (hp : p.val ∉ m.primeFactors) :
    q.val.abv (m:E) = 1 := by
  have hz : m.factorization p.val=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hh => hp (Nat.mem_primeFactors.mpr ⟨p.prop,hh,hm.ne'⟩))
  have hu := valNat p hm
  rw [← norm_atPlace,map_natCast]
  simpa only [VExact,hz,Nat.cast_zero,neg_zero,Real.rpow_zero] using hu

theorem six_unit (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hp : p.val ∉ Profile366.primes a b) (q : PPlace E p.val)
    (f : Flag) (hf : f ∈ shortList) (hm : f.form=1 ∨ f.form=3) :
    q.val.abv (detValue (1-u) (Z-Z^2*u) (f.i,f.j)) = 1 := by
  simp only [Profile366.primes,mem_insert,mem_union,not_or] at hp
  have h2 : q.val.abv 2 = 1 := by
    simpa using unit_nat q (m:=2) (by decide)
      (by rw [Nat.Prime.primeFactors (by decide : Nat.Prime 2),mem_singleton]; exact hp.1)
  have h3 : q.val.abv 3 = 1 := by
    simpa using unit_nat q (m:=3) (by decide)
      (by rw [Nat.Prime.primeFactors (by decide : Nat.Prime 3),mem_singleton]; exact hp.2.1)
  have hA := unit_nat q (show 0<a by omega) hp.2.2.1
  have hZ : IsIntegral ℤ Z := by
    refine ⟨Polynomial.X^2 + Polynomial.X + 1,?_,?_⟩
    · monicity!
    · simpa using hz
  have hU := cover_integral hu
  let d := detValue (1-u) (Z-Z^2*u)
  have hd (r : ℤ × ℤ) : IsIntegral ℤ (d r) :=
    ((isIntegral_intCast r.1).mul (hZ.sub ((hZ.pow 2).mul hU))).sub
      ((isIntegral_intCast r.2).mul (isIntegral_one.sub hU))
  have h2i : IsIntegral ℤ (2:E) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=E) 2)
  have h9i : IsIntegral ℤ (9:E) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=E) 9)
  have hco : IsIntegral ℤ ((2*Z+1)^3 * (3/u^3)^6 * (u^6-9)^3) :=
    ((((h2i.mul hZ).add isIntegral_one).pow 3).mul ((cover_reciprocal hu).pow 6)).mul
      (((hU.pow 6).sub h9i).pow 3)
  have hprod : q.val.abv ((d (0,1) * d (1,0) * d (1,-1)) * (d (1,-2) * d (1,1) * d (2,-1)) *
      ((2*Z+1)^3 * (3/u^3)^6 * (u^6-9)^3)) = 1 := by
    unfold d
    rw [six_factor hz hu]
    simp [map_mul,map_pow,h2,h3,hA]
  have h₁ := ((hd (0,1)).mul (hd (1,0))).mul (hd (1,-1))
  have h₃ := ((hd (1,-2)).mul (hd (1,1))).mul (hd (2,-1))
  obtain ⟨ha1,ha3⟩ := unit_parts q h₁ h₃ (unit_parts q (h₁.mul h₃) hco hprod).1
  obtain ⟨h01,hc⟩ := unit_parts q ((hd _).mul (hd _)) (hd _) ha1
  obtain ⟨h0,h1⟩ := unit_parts q (hd _) (hd _) h01
  obtain ⟨h34,h5⟩ := unit_parts q ((hd _).mul (hd _)) (hd _) ha3
  obtain ⟨h3',h4⟩ := unit_parts q (hd _) (hd _) h34
  have hr : (f.i,f.j) ∈ shortLines := by
    obtain ⟨r,_,rfl⟩ := mem_image.mp hf
    unfold shortRepresentative
    rw [(shortLines_realized r.val r.property).choose_spec.1]
    exact r.property
  have hlist : ∀ r ∈ shortLines, lineForm r = 1 ∨ lineForm r = 3 →
      r=(0,1) ∨ r=(1,0) ∨ r=(1,-1) ∨ r=(1,-2) ∨ r=(1,1) ∨ r=(2,-1) := by decide +kernel
  change q.val.abv (d (f.i,f.j)) = 1
  rcases hlist _ hr hm with h|h|h|h|h|h
  · rwa [h]
  · rwa [h]
  · rwa [h]
  · rwa [h]
  · rwa [h]
  · rwa [h]

theorem contact_supported {E : Type} [Field E] [NumberField E] {a b : ℕ} {Z u : E}
    (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u)) (f : Flag) (hf : f ∈ shortList)
    (hm : f.form=1 ∨ f.form=3) :
    contactSum ((Profile366.primes a b).subtype Nat.Prime) f (1-u) (Z-Z^2*u) =
      ∑' p, detAt f (1-u) (Z-Z^2*u) p := by
  symm
  apply tsum_eq_sum
  intro p hp
  have h := mt (Finset.mem_subtype (p:=Nat.Prime) (s:=Profile366.primes a b) (a:=p)).mpr hp
  apply le_antisymm _ (detAt_nonneg hn f p)
  apply le_trans _ (cover_finite hz hu p)
  apply sum_le_sum
  intro v _
  have he : v.val.abv ((f.i:E)*(Z-Z^2*u)-f.j*(1-u))=1 := six_unit ha hz hu h v f hf hm
  rw [he,Real.log_one,sub_zero]

end
end Global366
#check Global366.contact_supported
#print axioms Global366.six_factor
#print axioms Global366.six_unit
#print axioms Global366.contact_supported
