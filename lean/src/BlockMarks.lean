import BlockSeparate
import EnergyArchConj

/-! The preceding separation test specializes to precisely the
nonreal marks in ChainEstimates. This rules out the common-frame
shortcut and requires separate rows in both directions. -/
namespace Global366.SlotEnergy.Component.SymBlock
open GainLink.Packet NumberField Profile366
open scoped Classical ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {K P S : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype P] [Fintype S] {n t : ℕ} {up : Bool} {x y c d Z u : K}
  {a : P → Profile (Aut K)} {f : S → Profile (Aut K)}

def base (K : Type) [Field K] [NumberField K] : Aut K := AlgEquiv.refl

theorem differs (φ : K →+* ℂ) (hne : φ x * conj (φ y) ≠ φ y * conj (φ x)) :
    (base K).symm x * (conjugator φ).symm.symm y ≠
      (base K).symm y * (conjugator φ).symm.symm x := by
  intro h
  change x * conjugator φ y = y * conjugator φ x at h
  apply hne
  have hh := congrArg φ h
  rw [map_mul,map_mul,conjugator_spec,conjugator_spec,
    ComplexEmbedding.conjugate_coe_eq,ComplexEmbedding.conjugate_coe_eq] at hh
  exact hh

theorem active_both (D : Plan x y n a f) (hn : 0 < n) (φ : K →+* ℂ)
    (hne : φ x * conj (φ y) ≠ φ y * conj (φ x)) :
    (∃ i, peak n ≤ a i (base K) 2 ∧ a i (conjugator φ).symm 2 < peak n) ∧
    (∃ i, peak n ≤ a i (conjugator φ).symm 2 ∧ a i (base K) 2 < peak n) := by
  have hh := differs φ hne
  refine ⟨separate D hn (base K) (conjugator φ).symm hh,
    separate D hn (conjugator φ).symm (base K) ?_⟩
  intro he
  apply hh
  exact (mul_comm _ _).trans (he.symm.trans (mul_comm _ _))

omit [IsGalois ℚ K] in
theorem mark_differs (φ : K →+* ℂ) (hnr : notReal (φ Z) (φ u)) :
    φ (1-u) * conj (φ (Z-Z^2*u)) ≠ φ (Z-Z^2*u) * conj (φ (1-u)) := by
  simpa only [map_sub,map_one,map_mul,map_pow,notReal] using hnr

theorem no_fixed_heads (s : Residue n t up → Profile (Aut K)) (hn : 0 < n)
    (φ : K →+* ℂ) (hnr : notReal (φ Z) (φ u)) (g₀ : Aut K) :
    ¬Compatible (1-u) (Z-Z^2*u) c d g₀ s := by
  intro h
  exact differs φ (mark_differs φ hnr) (compatible_line h hn (base K) (conjugator φ).symm)

end
end Global366.SlotEnergy.Component.SymBlock
open Global366.SlotEnergy.Component.SymBlock
#print axioms differs
#print axioms active_both
#print axioms no_fixed_heads
