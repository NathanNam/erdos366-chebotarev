import OAI.NumberTheory.Beal.Jets.PrismTensor

/-! The signed powers of Witt Frobenius in Section 6. -/
namespace Global366.Jet.L63
open OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
variable {p : Nat.Primes} (F : Fontaine p)

def signedFrob (s : ℤ) : F.A ≃+* F.A :=
  if 0 ≤ s then F.frob s.toNat else (F.frob (-s).toNat).symm

end
end Global366.Jet.L63
