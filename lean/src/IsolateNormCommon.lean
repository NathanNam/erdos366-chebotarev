import IsolateNormSize
import IsolateNormAttain

namespace Global366.SlotEnergy.Component.Splice.Cross.Masked
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
variable {K : Type} [Field K] [NumberField K] {x y c d : K}
open Net

variable {ζ u : K}

/-- The same correction is available for all shifted and quiet profiles
at once. Each readout is realized using the original, unshifted companion. -/
theorem all_profiles (hz : ζ^2+ζ+1=0) (hu : u ≠ 0) (σ : K →+* ℂ)
    (he : Even n) (hn : 1 ≤ n) :
    ∃ t : K, (1-u)*secondC ζ u t - (ζ-ζ^2*u)*firstC ζ u t = 1 ∧
    ∀ (p : Samples K → Spec) (d₀ : Listing (Aut K)) (J : ℕ), 0 < J →
      let A := matrix n p label (1-u) (ζ-ζ^2*u) (firstC ζ u t) (secondC ζ u t) (schedule d₀ n J J)
      ∃ r : InfinitePlace K → A.S → ℝ,
        Owned A (1-u) (ζ-ζ^2*u) (firstC ζ u t) (secondC ζ u t) r ∧
        Realized A p (1-u) (ζ-ζ^2*u) ((1+2*ζ)/3) ((1-ζ)/3) (limitRows A r) ∧
        ∀ τ, Inputs.idealHS2 (fun ρ i j => limitRows A r ρ i j) τ < (coeff K J * (n:ℝ))^2 := by
  obtain ⟨t,hd,ht⟩ := Cross.small hz hu n
  refine ⟨t,hd,?_⟩
  intro p d₀ J hj
  obtain ⟨r,ho,ha⟩ := realized_owners p hd (companion u hz) σ d₀ hj he
  refine ⟨r,ho,ha,fun τ => ?_⟩
  let A := matrix n p label (1-u) (ζ-ζ^2*u) (firstC ζ u t) (secondC ζ u t) (schedule d₀ n J J)
  have hc : A.Corner := corner_matrix _ _ _ _ p label n _
  obtain ⟨h₁,h₂⟩ := budgets hd hc ho τ (ht τ)
  exact bound p (1-u) (ζ-ζ^2*u) (firstC ζ u t) (secondC ζ u t) d₀ J hn r τ h₁ h₂

end
end Global366.SlotEnergy.Component.Splice.Cross.Masked
open Global366.SlotEnergy.Component.Splice.Cross.Masked
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Masked.all_profiles
