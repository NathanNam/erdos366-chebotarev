import AP76Fragment

namespace Erdos366.Nested
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {I U J K V : Sector} {P Q : Plane} {d e H s Y S : ℝ} {r q : ℕ}

abbrev Space (X ι : Type) (r q : ℕ) := (X × Fresh ι r) × Fresh ι q

variable {X ι : Type}

def input (x : X → ι → ℤ) (r q : ℕ) : Space X ι r q → ι → ℤ :=
  old (old x r) q

def interim (w : Space X ι r q) := keep w.1

def output (w : Space X ι r q) := keep w

variable [Fintype ι] [DecidableEq ι]

def scene (A : Env X) (U K J V : Sector) (ι : Type) [Fintype ι] [DecidableEq ι] (r q : ℕ) :=
  arena (arena A U K (Box ι r)) J V (Box ι q)

theorem input_type {A : Env X} {x : X → ι → ℤ} (tx : A.Typed I x) :
    (scene A U K J V ι r q).Typed I (input x r q) :=
  old_type _ (old_type _ tx _) _

theorem output_type (A : Env X) (U K J V : Sector) (ι : Type) [Fintype ι]
    [DecidableEq ι] (r q : ℕ) :
    (scene A U K J V ι r q).Typed J output :=
  (y_type _ J V ι q).post liftBox

theorem interim_type (A : Env X) (U K J V : Sector) (ι : Type) [Fintype ι]
    [DecidableEq ι] (r q : ℕ) :
    (scene A U K J V ι r q).Typed U interim :=
  old_type _ ((y_type A U K ι r).post liftBox) q

omit [Fintype ι] [DecidableEq ι] in
theorem size {r q : ℕ} (hm : (modulus q : ℝ) ≤ 2 * Real.exp (Y + S + S))
    (w : Space X ι r q) (i : ι) : ((output w i).natAbs : ℝ) ≤ Real.exp (Y + 2*S) := by
  rw [show Y+2*S=Y+S+S by ring]
  exact keep_bound hm w i

end
end Erdos366.Nested
