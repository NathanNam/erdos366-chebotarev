import V57Ring
namespace Erdos366.Phase
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {X : Type} [TopologicalSpace X] {A : ClosedRing X}
variable {f g : X → ℂ}
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
variable {n : Type} {m l : X → Matrix n n ℂ} {u v : X → n → ℂ}

def Mat (A : ClosedRing X) (m : X → Matrix n n ℂ) : Prop :=
  ∀ i j, Ap A (fun x => m x i j)

def Vec (A : ClosedRing X) (u : X → n → ℂ) : Prop :=
  ∀ i, Ap A (fun x => u x i)

theorem mat_const (a : Matrix n n ℂ) : Mat A (fun _ => a) :=
  fun _ _ => ap_const _

theorem vec_const (a : n → ℂ) : Vec A (fun _ => a) :=
  fun _ => ap_const _

theorem mat_add (hm : Mat A m) (hl : Mat A l) : Mat A (fun x => m x + l x) :=
  fun i j => ap_add (hm i j) (hl i j)

theorem vec_add (hu : Vec A u) (hv : Vec A v) : Vec A (fun x => u x + v x) :=
  fun i => ap_add (hu i) (hv i)

theorem mat_t (hm : Mat A m) : Mat A (fun x => (m x)ᵀ) :=
  fun i j => hm j i

variable [Fintype n]

theorem mat_mul (hm : Mat A m) (hl : Mat A l) : Mat A (fun x => m x * l x) :=
  fun i j => ap_sum Finset.univ (a := fun k x => m x i k * l x k j)
    (fun k => ap_mul (hm i k) (hl k j))

theorem mat_action (hm : Mat A m) (hu : Vec A u) : Vec A (fun x => m x *ᵥ u x) :=
  fun i => ap_sum Finset.univ (a := fun j x => m x i j * u x j)
    (fun j => ap_mul (hm i j) (hu j))

theorem vec_dot (hu : Vec A u) (hv : Vec A v) : Ap A (fun x => u x ⬝ᵥ v x) :=
  ap_sum Finset.univ (a := fun i x => u x i * v x i)
    (fun i => ap_mul (hu i) (hv i))

variable [DecidableEq n]

theorem mat_pow (hm : Mat A m) (k : ℕ) : Mat A (fun x => (m x)^k) := by
  induction k with
  | zero => simpa using (mat_const (A := A) (1 : Matrix n n ℂ))
  | succ k ih => simp only [pow_succ]; exact mat_mul ih hm

end
end Erdos366.Phase
