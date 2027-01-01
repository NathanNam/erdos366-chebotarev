import T18Basis
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.Transport
open scoped TensorProduct

/-- At a fixed precision every integral tensor coefficient has a representative in the base. -/
theorem coeffLift (p : Nat.Primes) (E : Type) [Field E] (L : ℕ)
    (x : 𝓞 E ⊗[ℤ] ℤ_[p.val]) :
    ∃ a : 𝓞 E, (p.val : (prism p).R E)^L ∣ coeff p E x - (prism p).const E a := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a+b,?_⟩
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add ha hb
  | tmul a t =>
    let k := (PadicInt.toZModPow L t).val
    have hk : (p.val : ℤ_[p.val])^L ∣ t - k := by
      rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,
          map_sub,map_natCast,sub_eq_zero]
      exact (ZMod.natCast_zmod_val _).symm
    let f := ((prism p).incl E).comp (padic p)
    have hf : (p.val : (prism p).R E)^L ∣ f t - k := by
      simpa only [map_sub,map_pow,map_natCast] using map_dvd f hk
    refine ⟨a*k,?_⟩
    change (p.val : (prism p).R E)^L ∣ (prism p).const E a * f t - (prism p).const E (a*k)
    rw [map_mul,map_natCast,← mul_sub]
    exact dvd_mul_of_dvd_right hf _

variable {p : Nat.Primes} {E : Type} [Field E] {m : ℕ}

/-- A single integral matrix suffices for all entries of the inverse basis at precision L. -/
theorem matrixLift (F : Coordinates p E m) (hF : OverBase F.symm) (L : ℕ) :
    ∃ M : Matrix (Fin m) (Fin m) (𝓞 E), ∀ i j,
      (p.val : (prism p).R E)^L ∣
        (LinearMap.toMatrix' F.symm.toLinearMap) i j - (prism p).const E (M i j) := by
  obtain ⟨B,hB⟩ := hF
  choose A hA using fun i j => coeffLift p E L (B i j)
  refine ⟨Matrix.of A,fun i j => ?_⟩
  rw [LinearMap.toMatrix'_apply,LinearEquiv.coe_coe,hB]
  simpa [Pi.single_apply] using hA i j

end
end Erdos366.Cells
