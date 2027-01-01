import R18Indep
import Q18ValChoices

namespace Erdos366.Split
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer Erdos366.Flag
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι κ : Type} {m n : ℕ}
variable {a : ι → Fin m → E} {c : κ → Fin m → E} {b : κ → Fin n → E}
    (C : Clearing p (triangle a c b))

def top : Clearing p a where
  scale i := C.scale (.inl i)
  ne i := C.ne _
  lift i := upper (C.lift (.inl i))
  rep i k := by
    simpa only [upper,triangle, Sum.elim_inl,Fin.append_left] using C.rep (.inl i) (Fin.castAdd n k)

def bottom : Clearing p b where
  scale j := C.scale (.inr j)
  ne j := C.ne _
  lift j := lower (C.lift (.inr j))
  rep j k := by
    simpa only [lower,triangle, Sum.elim_inr,Fin.append_right] using C.rep (.inr j) (Fin.natAdd m k)

def crossRows (j : κ) := upper (C.lift (.inr j))

omit [NumberField E] in
theorem reassemble :
    C.lift = triangle (top C).lift (crossRows C) (bottom C).lift := by
  funext i
  cases i with
  | inl i =>
    have h : lower (C.lift (.inl i)) = (0 : Fin n → ((prism p).R E)) := by
      funext j
      apply (C.rep (.inl i) (Fin.natAdd m j)).zero
      simp [triangle]
    change C.lift (.inl i) = Fin.append (upper (C.lift (.inl i))) (0 : Fin n → ((prism p).R E))
    rw [← h, halves]
  | inr j => exact (halves (C.lift (.inr j))).symm

variable [Fintype ι] [Fintype κ]

omit [NumberField E] in
theorem split_charge (τ : ι → Layer.Slot p E) (σ : κ → Layer.Slot p E) (q : ι → ℕ) (r : κ → ℕ) :
    ∑ i, charge (Sum.elim τ σ) (Sum.elim q r) i (C.scale i) =
      (∑ i, charge τ q i ((top C).scale i)) + ∑ j, charge σ r j ((bottom C).scale j) := by
  rw [Fintype.sum_sum_type]
  rfl

omit [NumberField E] [Fintype ι] [Fintype κ] in
theorem scaled_independent (σ : κ → Layer.Slot p E) (hb : Independent σ b) :
    Independent σ (fun j => (bottom C).scale j • b j) :=
  fun i => (hb i).units_smul (fun j => Units.mk0 _ ((bottom C).ne j.val))

end
end Erdos366.Split
