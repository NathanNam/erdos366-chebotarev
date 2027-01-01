import GainOrtho
import Absolute

/-! The Gram matrix of two cover marks in the existing hexagonal coordinates.
The second mark may have either choice of the cube root of unity. -/
namespace Global366.Mark24
open scoped ComplexConjugate
open GainLink Read366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {Z U V : ℂ} {A : ℤ}

def gramPair (x y r s : ℂ) :=
  conj (hexA x y) * hexA r s + conj (hexB y) * hexB s

def markGram (Z U W V : ℂ) :=
  gramPair (1-U) (Z-Z^2*U) (1-V) (W-W^2*V)

theorem root_conj (hz : Z^2+Z+1=0) : conj Z = Z^2 := by
  have hc : Z^3=1 := by linear_combination (Z-1)*hz
  have hn : ‖Z‖=1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 3 ≠ 0)).mp
    rw [← norm_pow,hc,norm_one,one_pow]
  have h0 : Z ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  apply mul_right_cancel₀ h0
  rw [Complex.conj_mul',hn,Complex.ofReal_one,one_pow,← pow_succ,hc]

theorem root_conj_sq (hz : Z^2+Z+1=0) : conj (Z^2) = Z := by
  rw [← root_conj hz,starRingEnd_self_apply]

theorem gramPair_expand (x y r s : ℂ) :
    (Real.sqrt 3:ℂ)*gramPair x y r s =
      (2 * conj x + conj y) * r + (conj x + 2 * conj y) * s := by
  have h3 : (Real.sqrt 3:ℂ)^2=3 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have h3p : (Real.sqrt 3:ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0)
  have hscale : (hexScale:ℂ)^2=2/(Real.sqrt 3:ℂ) := by exact_mod_cast hexScale_sq
  unfold gramPair hexA hexB
  simp only [map_mul,map_add,map_div₀,Complex.conj_ofReal,map_ofNat]
  rw [show ∀ a b : ℂ, (hexScale:ℂ)*a*((hexScale:ℂ)*b)=(hexScale:ℂ)^2*(a*b)
      from fun a b => by ring,div_mul_div_comm,← sq,hscale]
  field_simp
  linear_combination conj y*s*h3

theorem same_gram (hz : Z^2+Z+1=0) (U V : ℂ) :
    markGram Z U Z V = (Real.sqrt 3:ℂ) * (1+conj U*V) := by
  have h3 : (Real.sqrt 3:ℂ)^2=3 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  apply mul_left_cancel₀ (by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0) :
    (Real.sqrt 3:ℂ) ≠ 0)
  unfold markGram
  rw [gramPair_expand,← mul_assoc,← sq,h3,map_sub,map_one,map_sub,map_mul,
    root_conj_sq hz,root_conj hz,show Z^2 = -1-Z by linear_combination hz]
  linear_combination (-2)*(1+conj U)*(1+V)*hz

theorem opposite_gram (hz : Z^2+Z+1=0) (U V : ℂ) :
    markGram Z U (Z^2) V = -(Real.sqrt 3:ℂ) * (conj U+V) := by
  have h3 : (Real.sqrt 3:ℂ)^2=3 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have h4 : (Z^2)^2=Z := by linear_combination Z*(Z-1)*hz
  apply mul_left_cancel₀ (by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0) :
    (Real.sqrt 3:ℂ) ≠ 0)
  unfold markGram
  rw [gramPair_expand,← mul_assoc,mul_neg,← sq,h3,h4,map_sub,map_one,map_sub,map_mul,
    root_conj_sq hz,root_conj hz,show Z^2 = -1-Z by linear_combination hz]
  linear_combination 2*(1+conj U)*(1+V)*hz

theorem opposite_zero (hz : Z^2+Z+1=0) :
    markGram Z U (Z^2) V = 0 ↔ V = -conj U := by
  have hs : (Real.sqrt 3:ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0)
  rw [opposite_gram hz,mul_eq_zero,neg_eq_zero,or_iff_right hs,add_comm,add_eq_zero_iff_eq_neg]

theorem opposite_partner (hu : FullPoly (A:ℂ) U = 0) :
    FullPoly (A:ℂ) (-conj U) = 0 := by
  have eq := congrArg conj hu
  simp only [FullPoly,map_pow,map_sub,map_mul,map_one,map_ofNat,map_zero,map_intCast] at eq
  unfold FullPoly
  rw [show (-conj U)^6=(conj U)^6 by ring,show (-conj U)^18=(conj U)^18 by ring]
  exact eq

theorem partner_unique (hz : Z^2+Z+1=0) (hu : FullPoly (A:ℂ) U=0) :
    ∃! V : ℂ, FullPoly (A:ℂ) V=0 ∧ markGram Z U (Z^2) V=0 :=
  ⟨-conj U,⟨opposite_partner hu,(opposite_zero hz).mpr rfl⟩,
    fun _ h => (opposite_zero hz).mp h.2⟩
end
end Global366.Mark24
#print axioms Global366.Mark24.root_conj
#print axioms Global366.Mark24.root_conj_sq
#print axioms Global366.Mark24.gramPair_expand
#print axioms Global366.Mark24.same_gram
#print axioms Global366.Mark24.opposite_gram
#print axioms Global366.Mark24.opposite_zero
#print axioms Global366.Mark24.opposite_partner
#print axioms Global366.Mark24.partner_unique
