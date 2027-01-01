import T18Step

namespace Erdos366.Transport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer Erdos366.Flag
open scoped TensorProduct
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

variable {S : Type} [CommRing S]

/-- Conjugate the inverse basis transformation, including both its source and its target. -/
def conjugate (e : S ≃+* S) (F : Col S m ≃ₗ[S] Col S m) : Col S m ≃ₗ[S] Col S m where
  toFun x := e ∘ F (e.symm ∘ x)
  invFun x := e ∘ F.symm (e.symm ∘ x)
  left_inv x := by simp [Function.comp_def]
  right_inv x := by simp [Function.comp_def]
  map_add' x y := by
    have he : e.symm ∘ (x+y) = e.symm ∘ x + e.symm ∘ y := by ext; simp
    rw [he,map_add]
    ext; simp
  map_smul' r x := by
    have he : e.symm ∘ (r • x) = e.symm r • (e.symm ∘ x) := by ext; simp
    rw [he,map_smul]
    ext; simp

theorem conjugate_apply (e : S ≃+* S) (F : Col S m ≃ₗ[S] Col S m) (x : Col S m) :
    conjugate e F (e ∘ x) = e ∘ F x := by
  change e ∘ F (e.symm ∘ (e ∘ x)) = _
  simp [Function.comp_def]

omit [NumberField E] in
theorem shifted_step (a : ι → Fin m → (prism p).R E) (F : Coordinates p E m)
    (u : Fin m → Tilt p) (ha : ∀ i j, step p E (a i j) = a i j)
    (x : Col ((prism p).R E) m) (i : ι) :
    corrected a (conjugate (step p E) F) (fun j => u j ^ p.val) (step p E ∘ x) i =
      step p E (corrected a F u x i) := by
  let t := fun j => cutoff p ((prism p).R E) (u j)
  let t' := fun j => cutoff p ((prism p).R E) (u j ^ p.val)
  have ht : taps t' (step p E ∘ x) = step p E ∘ taps t x := by
    funext j
    change t' j * step p E (x j) = step p E (t j * x j)
    rw [map_mul,step_cutoff]
  change (∑ j, a i j * conjugate (step p E) F (taps t' (step p E ∘ x)) j) =
    step p E (∑ j, a i j * F (taps t x) j)
  rw [ht,conjugate_apply,map_sum]
  simp only [Function.comp_apply,map_mul,ha]

end
end Erdos366.Transport
