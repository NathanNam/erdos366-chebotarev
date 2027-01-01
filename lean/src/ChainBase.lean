import VolEnd

/-! A certificate uses one square packet map M for all frequencies.
Its row changes may depend on the orders. The support condition permits
cutting each product without losing intermediate terms. -/
namespace Global366.SlotEnergy.Component.Chain
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]

abbrev Active (q : I → ℕ) (k : ℕ) := {i // k ≤ q i}

def cut (A : Matrix I I K) (o : I → ℕ) (k : ℕ) (e : Equiv.Perm I) :
    Matrix (Active o k) (Active o k) K :=
  A.submatrix Subtype.val (fun i => e i.val)

structure Cert (M : Matrix I I K) (q o : I → ℕ) (σ : K →+* ℂ) where
  e : Equiv.Perm I
  C : Matrix I I K
  orders : ∀ i, o i = q (e i)
  support : ∀ i j, q j < o i → C i j = 0
  built : ∀ k, Volume.Built ((cut C o k e).map σ)
  lead : ∀ i j, i ≤ j → (C*M) i j = if i = j then 1 else 0

def gate (i j : I) (A : Matrix (Fin 2) (Fin 2) K) : Matrix I I K :=
  Matrix.of fun r s =>
    if r = i then (if s = i then A 0 0 else if s = j then A 0 1 else 0)
    else if r = j then (if s = i then A 1 0 else if s = j then A 1 1 else 0)
    else if r = s then 1 else 0

end
end Global366.SlotEnergy.Component.Chain
