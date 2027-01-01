import BJ78Stable

namespace Erdos366.BinaryGate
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
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

open Erdos366.QuotientTerm Erdos366.VectorGate
open Erdos366.FreshGate (ambient)
variable {F : Type} [Field F] [Fintype F] {n : ℕ} {d : ℝ} {B C J : Sector}

def forkShape := Shape.branch .tip .tip

def Placed (d : ℝ) (B C J : Sector) :=
  Ordered ambient (tree B C J) ∧ Spin (pivot J) (-d) (halfWidth d) B ∧
    Spin (pivot J) d (halfWidth d) C

theorem placement (a : Scale (reach 1) d) :
    ∃ B C, Placed d B C (origin a) := by
  obtain ⟨p,t,j⟩ := start a
  have u : |pivot (origin a)| ≤ reach 1*d := by
    rw [t,abs_zero]
    exact mul_nonneg (le_trans (by norm_num) a.two) a.pos.le
  obtain ⟨B,l⟩ := spun a u (show |(-d)| ≤ d by rw [abs_neg,abs_of_pos a.pos])
  obtain ⟨C,r⟩ := spun a u (abs_of_pos a.pos).le
  have k := facing_triple a u p l r
  exact ⟨B,C,⟨j,k.separate a,(k.common a).1,(k.common a).2.1⟩,l,r⟩

def singlePlace (z : Input T F J n) (_ : Unit) := z

theorem realized (p : Placed d B C J) {z : Input T F J (2*n)}
    (e : Joined ambient (atom T F B n) (atom T F C n) z) :
    Realized (F := fun _ : Unit => F) (n := fun _ => 2*n) forkShape d (singlePlace z) := by
  intro _
  have ho : Ordered ambient (tree B C J) := p.1
  exact ⟨.fork J ho.1 ho.2.1 (.leaf B n ho.2.2.1) (.leaf C n ho.2.2.2),rfl,
    ⟨p.2.1,p.2.2,trivial,trivial⟩,.fork (.leaf ..) (.leaf ..) e⟩

theorem single_charge (z : Input T F J n) (h : ℝ) :
    charge (product (F := fun _ : Unit => F) (n := fun _ => n) (singlePlace z))
      (combinedAt (F := fun _ : Unit => F) (n := fun _ => n) (singlePlace z)) h =
        charge z.ctx z.val h := by
  rw [place_sum]
  simp [singlePlace]

end
end Erdos366.BinaryGate
