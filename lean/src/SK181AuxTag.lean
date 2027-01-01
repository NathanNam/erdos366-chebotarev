import OAI.NumberTheory.Beal.WindowPrice.System

/- Signed window prices. Adapted from WindowPrice/Test.lean, lines 67–120.
   All calculations use the original tests and laboratories. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 7600
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open NumberField Cone
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}

/-- Use a positive tag to encode *any* real parameter. Untagged windows
retain the ordinary zero shift because Real.log 0 = 0. No tag is read at runtime. -/
def Win.shift181 (w : Win K A) := Real.log w.tau

/-- Fee's intrinsic size term for a window. -/
def Win.rms181 [Finite X] (w : Win K A) : ℝ :=
  letI := Fintype.ofFinite X
  Real.log ((if w.cut.J = w.cut.I then (1 : ℝ) else 3) + Real.exp (2*w.shift181) *
    (𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ ((w.x x : K) / w.d)‖ ^ 2)) / 2

@[simp] def Cmd.fee181 [Finite X] : Cmd K A → ℝ
  | .tap _ => 0
  | .win w D => w.cut.I.mass * D.width * (psi (D.lo / D.hi) + w.rms181)

@[simp] def Cmd.discount181 : Cmd K A → ℝ
  | .tap _ => 0
  | .win w D => min (w.shift181 / D.hi) (w.shift181 / D.lo)


namespace Test
def discount181 (κ : ℝ) : Test K A →+ Test K A :=
  Multiset.mapAddMonoidHom fun ch => (ch.1, ch.2 - κ * ch.1.discount181)

/-- Sum of window fees, before multiplication by `κ`. -/
def fee181 [Finite X] : Test K A →+ ℝ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ch => ch.1.fee181)

@[simp] theorem fee_run181 [Finite X] (c : Cmd K A) (h : ℝ) :
    (run c h).fee181 = c.fee181 := by simp [run, fee181]


omit [NumberField K] in
@[simp] theorem discount_run181 (κ : ℝ) (c : Cmd K A) (h : ℝ) :
    (run c h).discount181 κ = run c (h - κ*c.discount181) := by simp [run, discount181]
end Test
end OAI.NumberTheory.Beal.WindowPrice
end

#print axioms OAI.NumberTheory.Beal.WindowPrice.Win.shift181
#print axioms OAI.NumberTheory.Beal.WindowPrice.Win.rms181
#print axioms OAI.NumberTheory.Beal.WindowPrice.Cmd.fee181
#print axioms OAI.NumberTheory.Beal.WindowPrice.Cmd.discount181
#print axioms OAI.NumberTheory.Beal.WindowPrice.Test.discount181
#print axioms OAI.NumberTheory.Beal.WindowPrice.Test.fee181
#print axioms OAI.NumberTheory.Beal.WindowPrice.Test.fee_run181
#print axioms OAI.NumberTheory.Beal.WindowPrice.Test.discount_run181
