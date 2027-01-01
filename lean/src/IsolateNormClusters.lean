import IsolateNormCommon
import LevelEnd

namespace Global366.SlotEnergy.Component.Splice.Cross.Masked
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
variable {K : Type} [Field K] [NumberField K] {x y c d : K}
open Net

open Tail Tail.Sink Tail.Sink.Exchange
variable {M : ℕ} {ζ u : K}

def block (T : Slots K M) (ζ u t : K) (n J : ℕ) (d₀ : Listing (Aut K)) (q : Axis T) :=
  Net.component (1-u) (ζ-ζ^2*u) (firstC ζ u t) (secondC ζ u t) n J d₀ (mask T (rep q))

/-- Simultaneous witnesses for every inverse-pair cluster, with a single
correction and a single polynomial for the sum of squared HS norms. -/
theorem clusters (T : Slots K M) (hz : ζ^2+ζ+1=0) (hu : u ≠ 0) (σ : K →+* ℂ)
    (he : Even n) (hn : 1 ≤ n) :
    ∃ t : K, (1-u)*secondC ζ u t - (ζ-ζ^2*u)*firstC ζ u t = 1 ∧
    ∀ (d₀ : Listing (Aut K)) (J : ℕ), 0 < J →
    ∃ r : ∀ q : Axis T, InfinitePlace K → (block T ζ u t n J d₀ q).S → ℝ,
      (∀ q, let A := block T ζ u t n J d₀ q
            Realized A (spec T (rep q)) (1-u) (ζ-ζ^2*u) ((1+2*ζ)/3) ((1-ζ)/3)
              (limitRows A (r q))) ∧
      (∀ q τ, Inputs.idealHS2 (fun ρ i j =>
        limitRows (block T ζ u t n J d₀ q) (r q) ρ i j) τ < (coeff K J * (n:ℝ))^2) ∧
      ∀ τ, (∑ q, Inputs.idealHS2 (fun ρ i j =>
        limitRows (block T ζ u t n J d₀ q) (r q) ρ i j) τ) ≤
          (Fintype.card (Aut K):ℝ) * (coeff K J * (n:ℝ))^2 := by
  obtain ⟨t,hd,ht⟩ := all_profiles hz hu σ he hn
  refine ⟨t,hd,?_⟩
  intro d₀ J hj
  let B := block T ζ u t n J d₀
  have aux (q : Axis T) :
      ∃ r : InfinitePlace K → (B q).S → ℝ,
        Realized (B q) (spec T (rep q)) (1-u) (ζ-ζ^2*u) ((1+2*ζ)/3) ((1-ζ)/3)
          (limitRows (B q) r) ∧
        ∀ τ, Inputs.idealHS2 (fun ρ i j => limitRows (B q) r ρ i j) τ <
          (coeff K J * (n:ℝ))^2 := by
    obtain ⟨r,_,hr,hb⟩ := ht (spec T (rep q)) d₀ J hj
    exact ⟨r,hr,hb⟩
  choose r ha hb using aux
  refine ⟨r,ha,hb,fun τ => ?_⟩
  refine (sum_le_sum (s:=univ) (fun q _ => (hb q τ).le)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast axis_count T) (sq_nonneg _)

end
end Global366.SlotEnergy.Component.Splice.Cross.Masked
open Global366.SlotEnergy.Component.Splice.Cross.Masked
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Masked.clusters
