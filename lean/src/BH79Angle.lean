import BH79Shape

namespace Erdos366.SiteGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.TapPrice Erdos366.GateExpansion Erdos366.BaseChange
open Erdos366.FreshGate Erdos366.ReplaceGate
open Erdos366.Nested (Shares)
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {F : Type} [Field F] [Finite F] {n : ℕ}
    {g : Angle} {d h : ℝ} {I B C J : Sector}

variable {R t : ℝ}

structure Subangle (R d : ℝ) (B C J : Sector) (g : Angle) : Prop where
  frame : g.all = ambient
  left : g.left ≤ B
  right : g.right ≤ C
  middle : g.mid ≤ J
  mass : g.ω = shareMass R d
  small : g.η ≤ 7.1*d

theorem Triple.subangle (a : Triple R d t B C J) (s : Scale R d) :
    ∃ g : Angle, Subangle R d B C J g := by
  have hp := s.pos
  have hd := s.bounds.2.2.1
  obtain ⟨ba,ca,ja⟩ := a.common s
  obtain ⟨w,x,r,b⟩ := s.widths
  let q := (1+d)*core R d
  let p := 10*Real.sqrt (shareMass R d)
  obtain ⟨pp,pe,pl,ph⟩ := s.aperture
  obtain ⟨rq,qd⟩ := s.wide
  have pq : 0 < q := r.trans rq
  obtain ⟨wa,wm⟩ := s.backup a.slope pl rfl pq
  have ht := abs_le.mp a.slope
  have z := s.masses.2.2
  obtain ⟨L,li,lm⟩ := cut_out _ z (s.inner (z := t-d) (by rw [abs_le];constructor <;> linarith))
  obtain ⟨V,vi,vm⟩ := cut_out _ z (s.inner (z := t+d) (by rw [abs_le];constructor <;> linarith))
  obtain ⟨M,mi,mm⟩ := cut_out _ z (s.inner (z := t) (by rw [abs_le];constructor <;> linarith))
  have lb := li.trans (a.left.inside r)
  have vc := vi.trans (a.right.inside r)
  have mj := mi.trans (a.middle.inside r)
  have ju : strip t (core R d) r ≤ strip t q pq :=
    Sector.le_iff.mpr ⟨sub_le_sub_left rq.le t,add_le_add_right rq.le t⟩
  have le := Sector.le_iff.mp li
  have ve := Sector.le_iff.mp vi
  simp only [strip] at le ve
  change core R d ≤ d^2/2 at b
  change core R d < q at rq
  change q ≤ d^2 at qd
  let g : Angle := {
    η := p, pos := pp, small := by unfold p; linarith
    ω := shareMass R d, omega_eq := by unfold p; linarith
    all := ambient, left := L, right := V, mid := M, wide := strip t q pq
    left_le := lb.trans ba, right_le := vc.trans ca
    mid_le_wide := mi.trans ju, wide_le := wa, all_lo := le_rfl, all_hi := le_rfl
    left_lt_wide := by change L.hi < t-q; nlinarith
    wide_lt_right := by change t+q < V.lo; nlinarith
    mass_left := lm, mass_right := vm, mass_mid := mm, mass_wide_le := wm
    mean_lo := by change t-q < (L.lo+V.lo)/2; linarith
    mean_hi := by change (L.hi+V.hi)/2 < t+q; linarith
    radii_wide := by
      intro x y z i k j hx hy hz hr he hv
      rw [Sector.mem_iff] at hx hy hz
      simp only [strip] at hz
      exact s.ratios (t := t) pl (by constructor <;> linarith)
        (by constructor <;> linarith) (by constructor <;> linarith) hr he hv }
  exact ⟨g,rfl,lb,vc,mj,rfl,ph⟩


end
end Erdos366.SiteGate
