import DA12Realize

namespace Erdos366.Phases
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Real

/-- Centers use alternate G-sized windows, leaving both endpoints of
the large circle free. Every translated band fits if its offsets are
in [-G/2,G/2]. -/
def center {H : ℕ} (G : ℝ) (j : Fin H) := (2*j.val+1:ℝ)*G

theorem center_room {H : ℕ} {G R : ℝ} (hg : 100 ≤ G) (hH : (H:ℝ) ≤ G^4)
    (hr : G^6 - 1 ≤ R) (j : Fin H) :
    G ≤ center G j ∧ center G j+G < R := by
  have g : 0 ≤ G := by linarith only [hg]
  have hj : (j.val:ℝ)+1 ≤ H := by exact_mod_cast j.isLt
  have h : 2*G^5+1 < G^6 := by
    nlinarith only [one_le_pow₀ (n:=5) (show 1 ≤ G by linarith only [hg]),
      mul_le_mul_of_nonneg_right hg (show 0 ≤ G^5 by positivity)]
  unfold center
  constructor
  · linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.val) g]
  · linarith only [hr,h,mul_le_mul_of_nonneg_right (hj.trans hH) g]

theorem center_gap {H : ℕ} {G : ℝ} (hg : 0 ≤ G) {j l : Fin H} (h : j < l) :
    center G j + 2*G ≤ center G l := by
  have hj : (j.val:ℝ)+1 ≤ l.val := by exact_mod_cast h
  unfold center
  linarith only [mul_le_mul_of_nonneg_right hj hg]

theorem fundamental {R x y : ℝ} {z : ℤ} (lx : 0 < x) (hx : x < R)
    (ly : 0 < y) (hy : y < R) (eq : x = y+z*R) : z = 0 := by
  have hr := lx.trans hx
  rcases lt_trichotomy z 0 with hz|hz|hz
  · have h : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    linarith only [eq,lx,hy,mul_le_mul_of_nonneg_right h hr.le]
  · exact hz
  · have h : 1 ≤ (z:ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
    linarith only [eq,ly,hx,mul_le_mul_of_nonneg_right h hr.le]

/-- Joint injectivity in slot, offset and winding. This includes the
case of two points of a single closed band. -/
def Injects {H : ℕ} (G R : ℝ) (t : Fin H → ℝ) :=
  ∀ (j l : Fin H) (x y : ℝ) (z : ℤ), |x| ≤ G/2 → |y| ≤ G/2 →
    t j+x = t l+y+z*R → j=l ∧ x=y ∧ z=0

theorem windows {H : ℕ} {G R : ℝ} {t : Fin H → ℝ} (hg : 100 ≤ G)
    (hH : (H:ℝ) ≤ G^4) (hr : G^6-1 ≤ R)
    (near : ∀ j, ∃ q : ℕ, |t j - (center G j + q*R)| < 1) :
    Injects G R t := by
  choose q hq using near
  let u := fun j x => t j + x - q j * R
  have cell (j : Fin H) (x : ℝ) (hx : |x| ≤ G/2) :
      center G j - G < u j x ∧ u j x < center G j + G := by
    obtain ⟨a,b⟩ := abs_lt.mp (hq j)
    obtain ⟨c,d⟩ := abs_le.mp hx
    unfold u
    constructor <;> linarith only [hg,a,b,c,d]
  have bounds (j : Fin H) (x : ℝ) (hx : |x| ≤ G/2) : 0 < u j x ∧ u j x < R := by
    obtain ⟨a,b⟩ := cell j x hx
    obtain ⟨c,d⟩ := center_room hg hH hr j
    exact ⟨by linarith only [c,a], b.trans d⟩
  intro j l x y z hx hy eq
  obtain ⟨a,b⟩ := bounds j x hx
  obtain ⟨c,d⟩ := bounds l y hy
  have ze : z + (q l:ℤ) - q j = 0 := by
    apply fundamental a b c d
    unfold u
    push_cast
    linarith only [eq]
  have same : u j x = u l y := by
    have z' := congrArg (fun n : ℤ => (n:ℝ)*R) ze
    push_cast at z'
    unfold u
    linarith only [eq,z']
  have h0 : 0 ≤ G := by linarith only [hg]
  obtain ⟨lj,rj⟩ := cell j x hx
  obtain ⟨ll,rl⟩ := cell l y hy
  have jl : j = l := by
    rcases lt_trichotomy j l with h|h|h
    · linarith only [same,rj,ll,center_gap h0 h]
    · exact h
    · linarith only [same,rl,lj,center_gap h0 h]
  subst l
  unfold u at same
  exact ⟨rfl,by linarith only [same],by omega⟩

end
end Erdos366.Phases
