import BH79Spin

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

variable {R t z : ℝ}
open Real

theorem Spin.next (s : Scale R d) (e : Spin t z (halfWidth d) B)
    (side : z = d ∨ z = -d) : Facing d (pivot B) B := by
  have hp := s.pos
  have hd := s.bounds.2.2.1
  have w := s.widths.1
  have fw := s.widths.2.1
  obtain ⟨p,l,m⟩ := bisect (d := d) w (by linarith)
  have r : (1-d)*halfWidth d ≤ radius d :=
    (width hp hd w (by linarith)).1.trans (m.trans (axis_le p))
  have a : arctan (radius d) = half d (halfWidth d) := by
    have pos : 0 < half d (halfWidth d) :=
      div_pos (sub_pos.mpr (arctan_strictMono (by linarith))) (by norm_num)
    have sm : half d (halfWidth d) < π/2 := by
      have nn : 0 ≤ arctan (d-halfWidth d) := arctan_nonneg.mpr (by linarith)
      unfold half
      linarith [arctan_lt_pi_div_two (d+halfWidth d),Real.pi_pos]
    exact arctan_tan (x := half d (halfWidth d)) (by linarith [Real.pi_pos]) sm
  have gap : arctan B.hi - arctan B.lo = 2*half d (halfWidth d) := by
    rw [e.lo,e.hi]
    unfold half
    rcases side with rfl|rfl
    · ring
    · rw [show -d+halfWidth d = -(d-halfWidth d) by ring,
        show -d-halfWidth d = -(d+halfWidth d) by ring,arctan_neg,arctan_neg]
      ring
  refine ⟨radius d,r,l,?_⟩
  constructor
  · rw [pivot_eq,zero_sub,arctan_neg,a]
    linarith
  · rw [pivot_eq,zero_add,a]
    linarith

theorem pivot_mem (B : Sector) : pivot B ∈ B := by
  have a := arctan_strictMono B.lt
  rw [Sector.mem_iff,← arctan_le_arctan_iff,← arctan_le_arctan_iff (x := pivot B),pivot_eq]
  constructor <;> linarith

theorem pivot_step {U : ℝ} (s : Scale R d) (a : |t| ≤ U) (hz : |z| ≤ d)
    (e : Band R d (t+z) B) : |pivot B| ≤ U + 2*d := by
  obtain ⟨x,y⟩ := e.tight s
  have p := Sector.mem_iff.mp (pivot_mem B)
  rw [abs_le] at a hz ⊢
  constructor <;> nlinarith [s.pos,s.bounds.2.2.1]

theorem facing_triple (s : Scale R d) (ht : |t| ≤ R*d) (p : Facing d t J)
    (l : Spin t (-d) (halfWidth d) B) (r : Spin t d (halfWidth d) C) :
    Triple R d t B C J := by
  obtain ⟨b,u,v,e⟩ := p
  have k : (1-d)*halfWidth d ≤ halfWidth d :=
    mul_le_of_le_one_left s.widths.1.le (by linarith [s.pos])
  refine ⟨ht,?_,r.band s ht (abs_of_pos s.pos).le k le_rfl,?_⟩
  · simpa only [sub_eq_add_neg] using l.band s ht (by rw [abs_neg,abs_of_pos s.pos]) k le_rfl
  · simpa using e.band s ht (by simpa using s.pos.le) u v


end
end Erdos366.SiteGate
