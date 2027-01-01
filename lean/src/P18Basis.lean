import P18Tally

namespace Erdos366.Layer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet

open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}
open Global366.SymStep
variable [IsGalois ℚ E] (τ : ι → Slot p E)
    (L : Col ((prism p).R E) m →ₗ[(prism p).R E] (ι → (prism p).R E))

def KernelBases (k : ι → ℕ) : Prop :=
  Nonempty (Module.Basis (Fin m) ((prism p).R E)
    (LinearMap.ker (requests (parameter τ) L k))) ∧
  Nonempty (Module.Basis (Fontaine.Branch p E × Fin m) (prism p).A
    (LinearMap.ker (requests (parameter τ) L k)))

theorem two_bases (k : ι → ℕ) (hf : Framed (parameter τ) L k) :
    KernelBases τ L k := by
  obtain ⟨B,hB,hk⟩ := hf
  have e : B.range = LinearMap.ker (requests (parameter τ) L k) :=
    Submodule.ext fun x => (hk x).trans LinearMap.mem_ker.symm
  let b := (Pi.basisFun ((prism p).R E) (Fin m)).map
    ((LinearEquiv.ofInjective B hB).trans (LinearEquiv.ofEq _ _ e))
  exact ⟨⟨b⟩,⟨((prism p).basis E).smulTower b⟩⟩

end
end Erdos366.Layer
