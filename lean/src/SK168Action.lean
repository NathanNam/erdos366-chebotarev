import Point
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Read366 TrivSqZeroExt
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5600
variable {p : Nat.Primes} {F : Fontaine p}

/-- An isometry of the coefficient field with an action on the Fontaine ring. -/
structure LiftAction (F : Fontaine p) where
  g : ℂ_[p] ≃+* ℂ_[p]
  norm : ∀ z, ‖g z‖ = ‖z‖
  e : F.A ≃+* F.A
  mem : ∀ u, u ∈ F.T ↔ e u ∈ F.T
  theta : ∀ u, F.θ (e u) = g (F.θ u)
  frob : ∀ j u, F.frob j (e u) = e (F.frob j u)

variable (A : LiftAction F)

def LiftAction.inv : LiftAction F where
  g := A.g.symm
  norm z := by rw [← A.norm (A.g.symm z),A.g.apply_symm_apply]
  e := A.e.symm
  mem u := by rw [A.mem (A.e.symm u),A.e.apply_symm_apply]
  theta u := by apply A.g.injective; rw [← A.theta,A.e.apply_symm_apply,A.g.apply_symm_apply]
  frob j u := by apply A.e.injective; rw [← A.frob,A.e.apply_symm_apply,A.e.apply_symm_apply]

theorem LiftAction.shift (j : ℕ) (u : F.A) :
    F.atShift j (A.e u) = A.g (F.atShift j u) := by
  rw [Fontaine.atShift_apply,A.frob,A.theta];rfl

def LiftAction.col (X : Col F) : Col F := (A.e X.1,A.e X.2)

theorem LiftAction.vexact {x : ℂ_[p]} {a : ℝ} (h : VExact p.val x a) :
    VExact p.val (A.g x) a := by
  simpa only [VExact,A.norm] using h

end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.LiftAction
#print axioms Global366.SlotEnergy.LiftAction.inv
#print axioms Global366.SlotEnergy.LiftAction.shift
#print axioms Global366.SlotEnergy.LiftAction.col
#print axioms Global366.SlotEnergy.LiftAction.vexact
