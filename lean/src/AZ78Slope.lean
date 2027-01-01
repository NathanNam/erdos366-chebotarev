import AZ78Distant


namespace Erdos366.GuardShift
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection
open Erdos366.SharedEval
variable {α : Type} {u : Ultrafilter α} {f : ℝ → Asymptotic u → Prop}
    {M L : ℝ} {x y : ℝ} {p q : Asymptotic u}

def Growth (f : ℝ → Asymptotic u → Prop) (M L : ℝ) :=
  ∀ x p, f x p → p ≤ Asymptotic.const u (M+L*|x|)

/-- Every secant is bounded by the slope of a global linear envelope.
The argument works directly in the asymptotic order. -/
theorem Curve.control (a : Curve f) (h : Growth f M L) (hl : 0 ≤ L)
    (hx : f x p) (hy : f y q) :
    q ≤ p + Asymptotic.const u (L*|y-x|) := by
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  obtain ⟨t,w,ht,hw,b⟩ := distant x y M L ε hl hε
  obtain ⟨z,hz,_⟩ := a.1 w
  have first : (1-t) • p ≤ p := by
    rw [sub_smul,one_smul]
    exact sub_le_self _ (smul_nonneg ht.1 (a.2.1 _ _ hx))
  have second := smul_le_smul_of_nonneg_left (h w z hz) ht.1
  rw [← Asymptotic.const_mul] at second
  have v := a.2.2 ht hx hz (show f ((1-t)*x+t*w) q by rwa [hw])
  refine v.trans ((add_le_add first second).trans ?_)
  rw [add_assoc,← map_add]
  exact add_le_add le_rfl (Asymptotic.const_le.mpr b)

theorem Curve.scalar (a : Curve f) (h : Growth f M L) (hx : f x p) :
    Asymptotic.const u (Asymptotic.st p) = p :=
  Asymptotic.const_st_of_nonneg (a.2.1 _ _ hx) (h _ _ hx)

theorem Curve.lipschitz (a : Curve f) (h : Growth f M L) (hl : 0 ≤ L)
    (hx : f x p) (hy : f y q) :
    |Asymptotic.st q - Asymptotic.st p| ≤ L*|y-x| := by
  have forward := a.control h hl hx hy
  have reverse := a.control h hl hy hx
  rw [← a.scalar h hx,← a.scalar h hy,← map_add, Asymptotic.const_le] at forward
  rw [← a.scalar h hx,← a.scalar h hy,← map_add, Asymptotic.const_le,abs_sub_comm x y] at reverse
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end Erdos366.GuardShift
