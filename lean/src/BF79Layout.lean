import BF79Radii

namespace Erdos366.FreshGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor

def ambient : Sector := ⟨-1,1,by norm_num⟩

structure Fits (d : ℝ) (J : Sector) (g : Angle) : Prop where
  frame : g.all = ambient
  left_lo : g.left.lo = -d-d^2/2
  left_hi : g.left.hi = -d+d^2/2
  right_lo : g.right.lo = d-d^2/2
  right_hi : g.right.hi = d+d^2/2
  subset : g.mid ≤ J
  inside : J ≤ g.all
  near : (1-d)*J.mass ≤ g.ω
  small : g.η ≤ 7.1*d

theorem layout {d w b : ℝ} (hp : 0 < d) (hd : d ≤ 1/100) (pw : 0 < w)
    (hw : w = d^2/2) (pb : 0 < b) (bl : b ≤ w) (bm : (strip d w pw).mass ≤ axis b) :
    ∃ g : Angle, Fits d (strip 0 b pb) g := by
  let m := (strip d w pw).mass
  have pm : 0 < m := Sector.mass_pos _
  obtain ⟨M,mj,me⟩ := choose_mid pb pm bm
  obtain ⟨lo,hi⟩ := width hp hd pw (by nlinarith)
  have mx : m ≤ w := hi.trans (axis_le pw)
  let a := 10 * Real.sqrt m
  have ap : 0 < a := by unfold a; positivity
  have ae : a^2 = 100*m := by unfold a; rw [mul_pow,Real.sq_sqrt pm.le]; ring
  have md : d^2/4 ≤ m := by
    apply le_trans _ lo
    nlinarith [mul_le_mul_of_nonneg_right hd pw.le]
  have al : 5*d ≤ a := by nlinarith
  have ah : a ≤ 7.1*d := by nlinarith
  let q := (1+d)*w
  have pq : 0 < q := by unfold q; positivity
  have wq : w < q := by unfold q; nlinarith
  have qs : q ≤ d^2 := by unfold q; nlinarith [mul_le_mul_of_nonneg_right hd pw.le]
  have jq : strip 0 b pb ≤ strip 0 q pq :=
    Sector.le_iff.mpr ⟨sub_le_sub_left (bl.trans wq.le) _,add_le_add_right (bl.trans wq.le) _⟩
  have qa : strip 0 q pq ≤ ambient := by
    rw [Sector.le_iff]; simp only [strip, ambient]; constructor <;> nlinarith
  have qm : (strip 0 q pq).mass ≤ (1+a)*m := by
    rw [center]
    apply (axis_le pq).trans
    apply le_trans _ (mul_le_mul (show 1+5*d ≤ 1+a by linarith) lo (by nlinarith) (by linarith))
    unfold q
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) pw.le
  let g : Angle := {
    η := a, pos := ap, small := by linarith
    ω := m, omega_eq := by linarith
    all := ambient, left := strip (-d) w pw, right := strip d w pw
    mid := M, wide := strip 0 q pq
    left_le := by rw [Sector.le_iff]; simp only [strip,ambient]; constructor <;> nlinarith
    right_le := by rw [Sector.le_iff]; simp only [strip,ambient]; constructor <;> nlinarith
    mid_le_wide := mj.trans jq, wide_le := qa, all_lo := le_rfl, all_hi := le_rfl
    left_lt_wide := by simp only [strip]; nlinarith
    wide_lt_right := by simp only [strip]; nlinarith
    mass_left := mirror pw, mass_right := rfl, mass_mid := me, mass_wide_le := qm
    mean_lo := by simp only [strip]; linarith
    mean_hi := by simp only [strip]; linarith
    radii_wide := fun hx hy hz => shares hp hd hw qs al hx hy hz }
  refine ⟨g,rfl,?_,?_,?_,?_,mj,jq.trans qa,?_,ah⟩
  · exact congrArg (-d-·) hw
  · exact congrArg (-d+·) hw
  · exact congrArg (d-·) hw
  · exact congrArg (d+·) hw
  · rw [center]
    exact (mul_le_mul_of_nonneg_left ((axis_le pb).trans bl) (by linarith : 0 ≤ 1-d)).trans lo

theorem root {d : ℝ} (hp : 0 < d) (hd : d ≤ 1/100) :
    ∃ g : Angle, Fits d (strip 0 (d^2/2) (by positivity)) g :=
  layout hp hd (by positivity) rfl (by positivity) le_rfl
    (width hp hd (by positivity) (by nlinarith)).2

end
end Erdos366.FreshGate
