import W19Length
import W19BasisMatrix

namespace Erdos366.FrameCost
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage

section
variable {p : Nat.Primes} {S M : Type} [CommRing S] [Algebra (prism p).A S]
  [AddCommGroup M] [Module S M] {x : Tilt p} {L : ℕ} {ι : Type}

def transfer (U : Submodule S M) :
    let _ := Module.compHom M (algebraMap (prism p).A S)
    (M ≃ₗ[(prism p).A] (ι → Trunc p x L)) → Submodule (Trunc p x L) (ι → Trunc p x L) :=
  let _ := Module.compHom M (algebraMap (prism p).A S)
  let _ : IsScalarTower (prism p).A S M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  fun e => carry e (D_surjective p (bracket p x) L) U

theorem transfer_fg [Module.Finite (prism p).A S] (U : Submodule S M) (hu : U.FG) :
    let _ := Module.compHom M (algebraMap (prism p).A S)
    ∀ e : M ≃ₗ[(prism p).A] (ι → Trunc p x L), (transfer U e).FG := by
  intro _ e
  let _ : IsScalarTower (prism p).A S M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact carry_fg e (D_surjective p (bracket p x) L) hu
end

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
    {x : Tilt p} {L m : ℕ}

local notation "D₀" => L62.Trunc p x L
local notation "M₀" => ((Fin m × Over.Ix E) → D₀)

/-- Use the same β for every submodule of the fixed frame. -/
def encode (U : Submodule ((prism p).R E) (cols p E x L m)) : Submodule D₀ M₀ :=
  transfer U (beta x L (integral p E m))

theorem encode_fg {U : Submodule ((prism p).R E) (cols p E x L m)} (hu : U.FG) :
    (encode U).FG := by
  let _ := slot_finite (prism p) E
  exact transfer_fg U hu (beta x L (integral p E m))

theorem encode_inf (U W : Submodule ((prism p).R E) (cols p E x L m)) :
    encode (U ⊓ W) = encode U ⊓ encode W := by
  ext y
  rfl

theorem encode_length (hx : x ≠ 0) (U : Submodule ((prism p).R E) (cols p E x L m)) (hu : U.FG) :
    dlength p x L (M₀ ⧸ encode U) = aLength p ((prism p).R E) (cols p E x L m ⧸ U) := by
  let _ := slot_free (prism p) E
  let _ := slot_finite (prism p) E
  obtain ⟨_,h⟩ := frame_refined ((prism p).R E) x hx L m
  exact carry_length h U hu (beta x L (integral p E m))

theorem encode_mem (U : Submodule ((prism p).R E) (cols p E x L m)) (y : Col ((prism p).R E) m) :
    Drop.red p x L _ (integral p E m y) ∈ encode U ↔ project p E x L m y ∈ U := by
  rw [← beta_red]
  let e := beta x L (integral p E m)
  change e.symm (e _) ∈ U ↔ _
  rw [e.symm_apply_apply]

end
end Erdos366.FrameCost
