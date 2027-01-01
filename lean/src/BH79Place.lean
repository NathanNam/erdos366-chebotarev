import BH79Axis
import BH79Tree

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

variable {R : ℝ}

theorem descend (s : Scale R d) (p : Facing d (pivot J) J)
    (l r : Plan n) (e : |pivot J| + space d (.fork l r) ≤ R*d)
    (bl : Spin (pivot J) (-d) (halfWidth d) B)
    (cr : Spin (pivot J) d (halfWidth d) C) :
    Triple R d (pivot J) B C J ∧
    (Facing d (pivot B) B ∧ |pivot B|+space d l ≤ R*d) ∧
    (Facing d (pivot C) C ∧ |pivot C|+space d r ≤ R*d) := by
  obtain ⟨a,b,c⟩ := room s.pos l r e
  have g := facing_triple s a p bl cr
  have bn := g.left
  rw [sub_eq_add_neg] at bn
  have le := pivot_step s (le_refl |pivot J|) (by rw [abs_neg,abs_of_pos s.pos]) bn
  have re := pivot_step s (le_refl |pivot J|) (abs_of_pos s.pos).le g.right
  exact ⟨g,⟨bl.next s (.inr rfl), by linarith⟩,cr.next s (.inl rfl), by linarith⟩

theorem place (s : Scale R d) (A : Plan n)
    (p : Facing d (pivot J) J) (jr : J ≤ ambient)
    (e : |pivot J|+space d A ≤ R*d) :
    ∃ t : Layout ambient J n, plan t = A ∧ Directed d t := by
  induction A generalizing J with
  | leaf k => exact ⟨.leaf J k jr,rfl,trivial⟩
  | fork l r ih ik =>
    have a := (room s.pos l r e).1
    obtain ⟨B,bl⟩ := spun s a (show |(-d)| ≤ d by rw [abs_neg,abs_of_pos s.pos])
    obtain ⟨C,cr⟩ := spun s a (abs_of_pos s.pos).le
    obtain ⟨g,⟨lb,le⟩,rb,re⟩ := descend s p l r e bl cr
    obtain ⟨x,hx,dx⟩ := ih lb (g.common s).1 le
    obtain ⟨y,hy,dy⟩ := ik rb (g.common s).2.1 re
    exact ⟨.fork J jr (g.separate s) x y, by rw [plan,hx,hy],bl,cr,dx,dy⟩

def origin (s : Scale R d) := strip 0 (halfWidth d) s.widths.1

theorem start (s : Scale R d) : Facing d (pivot (origin s)) (origin s) ∧
    pivot (origin s) = 0 ∧ origin s ≤ ambient := by
  have a : Facing d 0 (origin s) := by
    refine ⟨halfWidth d,mul_le_of_le_one_left s.widths.1.le (by linarith [s.pos]),le_rfl,?_⟩
    constructor <;> simp [origin,strip]
  have p := a.unique
  obtain ⟨w,x,_⟩ := s.widths
  exact ⟨p.symm ▸ a,p,by
    rw [Sector.le_iff]
    simp only [ambient,origin,strip]
    constructor <;> linarith [s.bounds.2.2.1]⟩


end
end Erdos366.SiteGate
