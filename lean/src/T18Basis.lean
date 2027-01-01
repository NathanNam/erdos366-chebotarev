import T18Coordinates
import T18Padic

namespace Erdos366.Transport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer Erdos366.Flag
open scoped TensorProduct
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

/-- The basis coefficients of Spectral 7636 act through this tensor map. -/
def coeff (p : Nat.Primes) (E : Type) [Field E] :
    𝓞 E ⊗[ℤ] ℤ_[p.val] →+* (prism p).R E :=
  (Algebra.TensorProduct.lift ((prism p).const E).toIntAlgHom
    (((prism p).incl E).comp (padic p)).toIntAlgHom (fun _ _ => Commute.all ..)).toRingHom

omit [NumberField E] in
theorem step_coeff (x : 𝓞 E ⊗[ℤ] ℤ_[p.val]) :
    step p E (coeff p E x) = coeff p E x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | tmul a t =>
    change step p E ((prism p).const E a * (padic p t ⊗ₜ[ℤ] (1 : 𝓞 E))) =
      (prism p).const E a * (padic p t ⊗ₜ[ℤ] (1 : 𝓞 E))
    rw [map_mul,step_const,step_tensor,frob_padic]

/-- The given inverse basis map is represented by a matrix of integral tensor entries. -/
def OverBase (F : Coordinates p E m) : Prop :=
  ∃ B : Fin m → Fin m → 𝓞 E ⊗[ℤ] ℤ_[p.val], ∀ x i, F x i = ∑ j, coeff p E (B i j) * x j

omit [NumberField E] in
theorem basis_fixed (F : Coordinates p E m) (hF : OverBase F) :
    conjugate (step p E) F = F := by
  obtain ⟨B,hB⟩ := hF
  apply LinearEquiv.ext
  intro x
  obtain ⟨v,rfl⟩ : ∃ v, step p E ∘ v = x :=
    ⟨(step p E).symm ∘ x, by ext j; simp⟩
  rw [conjugate_apply]
  funext i
  simp only [Function.comp_apply,hB,map_sum,map_mul,step_coeff]

end
end Erdos366.Transport
