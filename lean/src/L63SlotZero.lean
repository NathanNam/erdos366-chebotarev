module
public import OAI.NumberTheory.Beal.Jets.PrismTensor
import all OAI.NumberTheory.Beal.Jets.PrismConstruction

/-! Expose the upstream principal kernel at a single shift. -/
namespace Global366.Jet.L63
open OAI.NumberTheory.Beal.Jets NumberField
noncomputable section
set_option autoImplicit false
variable {p : Nat.Primes} (F : Fontaine p) {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

public def zeroXi (g : Fontaine.Branch p K) : F.R K := F.eta 0 g

public theorem zeroXi_ker (g : Fontaine.Branch p K) (a : F.R K) :
    F.ev 0 g a = 0 ↔ zeroXi F g ∣ a :=
  F.kernel 0 g a

public theorem zeroXi_regular (g : Fontaine.Branch p K) :
    zeroXi F g ∈ nonZeroDivisors (F.R K) := by
  obtain ⟨b,hb⟩ := F.eta_dvd 0 g
  have h := F.xi_regular K 0
  rw [hb, mul_mem_nonZeroDivisors] at h
  exact h.1

end
end Global366.Jet.L63
