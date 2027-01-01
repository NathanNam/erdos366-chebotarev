import W19BasisReduce
import N64AlgReduce
import OAI.NumberTheory.Beal.Jets.Over

namespace Erdos366.FrameCost
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage

variable {p : Nat.Primes} {E : Type} [Field E] {ι : Type} {m : ℕ}

/-- Compatibility with the actual reduction map from the capacity theorem. -/
theorem beta_red (x : Tilt p) (L : ℕ)
    (e : Col ((prism p).R E) m ≃ₗ[(prism p).A] (ι → (prism p).A))
    (y : Col ((prism p).R E) m) :
    beta x L e (project p E x L m y) = Drop.red p x L ι (e y) :=
  beta_project x L e y

/-- Expand each entry against the same integral basis as the arithmetic
probe. The indices are the original column index and the integral basis index. -/
def integral (p : Nat.Primes) (E : Type) [Field E] [NumberField E] (m : ℕ) :
    Col ((prism p).R E) m ≃ₗ[(prism p).A] ((Fin m × Over.Ix E) → (prism p).A) :=
  let c : (prism p).R E ≃ₗ[(prism p).A] (Over.Ix E → (prism p).A) :=
    ((Over.basis E).baseChange (prism p).A).equivFun
  { toFun := fun y i => c (y i.1) i.2
    invFun := fun b j => c.symm (fun k => b (j,k))
    left_inv := fun y => funext fun j => c.symm_apply_apply (y j)
    right_inv := fun b => funext fun i =>
      congrFun (c.apply_symm_apply (fun k => b (i.1,k))) i.2
    map_add' := fun y z => funext fun i => congrFun (map_add c (y i.1) (z i.1)) i.2
    map_smul' := fun a y => funext fun i => congrFun (map_smul c a (y i.1)) i.2 }

variable [NumberField E]

theorem integral_apply (y : Col ((prism p).R E) m) (j : Fin m) (k : Over.Ix E) :
    integral p E m y (j,k) =
      Over.proj (K := E) (A := (prism p).A) k (y j) := rfl

theorem integral_const (y : Fin m → 𝓞 E) (j : Fin m) (k : Over.Ix E) :
    integral p E m (fun i => (prism p).const E (y i)) (j,k) =
      ((Over.basis E).equivFun (y j) k : (prism p).A) :=
  Over.proj_r k (y j)

theorem beta_integral (x : Tilt p) (L : ℕ) (y : Col ((prism p).R E) m)
    (j : Fin m) (k : Over.Ix E) :
    beta x L (integral p E m) (project p E x L m y) (j,k) =
      Ideal.Quotient.mk (cutIdeal p (bracket p x) L)
        (Over.proj (K := E) (A := (prism p).A) k (y j)) := by
  rw [beta_red]
  rfl

end
end Erdos366.FrameCost
