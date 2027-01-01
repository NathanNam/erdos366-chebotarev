import DegreeContact
import Box200

/-! The two triples have exactly the same deficit from their joint
geometric ceilings. Adding independent contact allowances cannot
give the required estimate, even after the increase in the scan. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

open Real
variable {a : ℕ} {Z u : E} {e : E →ₐ[ℚ] ℂ}

def tripleContact (n : ℤ) (x y : E) :=
  ∑ f ∈ shortList.filter (fun f => f.form = n), ∑' p, detAt f x y p

def triangleLoss (a : ℕ) (x y : E) :=
  archMean x y - ((log a + 6*log 2)/24 + log 3/4)

theorem triangle_lower (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u)) :
    0 ≤ triangleLoss a (1-u) (Z-Z^2*u) := by
  let x := 1-u
  let y := Z-Z^2*u
  have ne : x*y*(x+y) ≠ 0 := by
    have h0 : x ≠ 0 := by simpa using hn.2 0
    refine mul_ne_zero (mul_ne_zero h0 hn.1) ?_
    intro hh
    apply hn.2 (-1)
    simpa [x,y] using eq_neg_of_add_eq_zero_left hh
  have id : x*y*(x+y) = u^3-1 := by
    have h := det_one_product hz u
    simp [detValue] at h
    unfold x y
    linear_combination -h
  have hh := HexContacts.arch_min ne
  have hq : meanLog (u^3-1) = (log a+6*log 2)/8 := by
    simpa [sub_eq_add_neg] using shift_mean ha hu (t:=-1) (Or.inr rfl)
  change meanLog (x*y*(x+y)) + 3*(log 3/4) ≤ 3*archMean x y at hh
  rw [id,hq] at hh
  change 0 ≤ triangleLoss a x y
  unfold triangleLoss
  linarith only [hh]

theorem exact_triangles (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u)) :
    let x := 1-u
    let y := Z-Z^2*u
    tripleContact 1 x y = 3*(projective x y - log 3/4 - triangleLoss a x y) ∧
    tripleContact 3 x y = 3*(projective x y + log 3/4 - triangleLoss a x y) := by
  obtain ⟨hc,hc'⟩ := cover_contacts ha hz hu hn
  dsimp only [tripleContact,triangleLoss]
  constructor <;> linarith only [hc,hc']

variable [IsGalois ℚ E]

theorem triangle_upper (ha : 2^60 ≤ a) (e : E →ₐ[ℚ] ℂ) (hk : InCoverField (-(a:ℤ)) E)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) :
    triangleLoss a (1-u) (Z-Z^2*u) ≤ 0.005 := by
  rw [triangleLoss,exact_cover_arch ha e hk hz hu]
  linarith only [arch_upper (b:=0) ha]

theorem exact_discount (ha : 2^60 ≤ a) (e : E →ₐ[ℚ] ℂ)
    (hk : InCoverField (-(a:ℤ)) E) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u)) :
    let x := 1-u
    let y := Z-Z^2*u
    let h := projective x y
    0 ≤ triangleLoss a x y ∧ triangleLoss a x y ≤ 0.005 ∧
    3*(h-log 3/4) - tripleContact 1 x y =
      3*(h+log 3/4) - tripleContact 3 x y ∧
    3*(h-log 3/4) - tripleContact 1 x y ≤ 0.015 := by
  have hb := triangle_upper ha e hk hz hu
  obtain ⟨h1,h3⟩ := exact_triangles ha hz hu hn
  dsimp only
  refine ⟨triangle_lower ha hz hu hn,hb,?_,?_⟩ <;> linarith only [h1,h3,hb]

/-- The two separately charged triples alone exceed the relaxed target.
This is a limitation of this upper bound, not a violation of the target. -/
theorem independent_gap (ha : 2^60 ≤ a) (e : E →ₐ[ℚ] ℂ)
    (hk : InCoverField (-(a:ℤ)) E) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    {S : Finset Nat.Primes} (ho : Off S (1-u) (Z-Z^2*u)) :
    let x := 1-u
    let y := Z-Z^2*u
    relaxedTarget a x y S + 1.25 + 0.0104*log a <
      Profile366.contact + 0.41021*tripleContact 1 x y + 0.19961*tripleContact 3 x y := by
  have hA : -(a:ℤ) ≤ -(2^60) := neg_le_neg (by exact_mod_cast ha)
  obtain ⟨h1,h3⟩ := cover_contacts ha hz hu hn
  have hf := cover_finite_strong hA hz hu
  have hh := exact_cover_arch ha e hk hz hu
  have he : tail200 a ≤ 0.0102*log a := by
    have hl := Real.log_natCast_nonneg a
    unfold tail200
    apply max_le <;> linarith only [hl,Real.log_two_gt_d9]
  have hfee := Spectral93.fee_sharp
  have hl := Real.log_natCast_nonneg a
  dsimp only [relaxedTarget,Target,tripleContact]
  rw [← height_eq S ho,Asource_eq]
  unfold projective at h1 h3 ⊢
  unfold mass Profile366.contact
  linarith only [h1,h3,hh,hf,he,hfee,hl,arch_upper (b:=0) ha,
    Real.log_two_gt_d9,Real.log_two_lt_d9,Spectral93.log_three.1,Spectral93.log_three.2]

end
end Global366

#print axioms Global366.exact_triangles
#print axioms Global366.exact_discount
#print axioms Global366.independent_gap
