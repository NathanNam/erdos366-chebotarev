import SK169Small
import PivotChainEnd

/-! Use one small companion both to build all the clusters and to read them.
No change of companion to the special hexagonal coordinates is required. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open Masked Net Station
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7400000
set_option maxRecDepth 5600
variable {K : Type} [Field K] [NumberField K] {M n j : ℕ}

theorem certify_mark (T : Slots K M) (x y : K) (hy : y ≠ 0)
    (σ : K →+* ℂ) (d₀ : Listing (Aut K))
    (he : Even n) (hn : 1 ≤ n) (hj : 0 < j) :
    Nonempty (Certified T x y n j) := by
  obtain ⟨c,d,hd,ht⟩ := Cross.small_general (x := x) hy n
  let B := fun q : Axis T => Net.component x y c d n j d₀ (mask T (rep q))
  have e (q : Axis T) : Nonempty (Index T q (B q) j) := by
    obtain ⟨f,hf⟩ := registration T q n j x y c d d₀ hj he
    exact ⟨⟨f,hf⟩⟩
  obtain ⟨D⟩ := fit T B (fun q => Classical.choice (e q)) hj
    (fun q => (Net.all_events hd (ownerProfile T q) label d₀ hj he).1)
  have aux (q : Axis T) :
      ∃ r : InfinitePlace K → (B q).S → ℝ,
        Realized (B q) (spec T (rep q)) x y c d (limitRows (B q) r) ∧
        ∀ τ, Inputs.idealHS2 (fun ρ i a => limitRows (B q) r ρ i a) τ <
          (Cross.coeff K j * (n:ℝ))^2 := by
    let p := spec T (rep q)
    obtain ⟨r,ho,ha⟩ := realized_owners p hd hd σ d₀ hj he
    refine ⟨r,ha,fun τ => ?_⟩
    let A := matrix n p label x y c d (schedule d₀ n j j)
    have hc : A.Corner := corner_matrix _ _ _ _ p label n _
    obtain ⟨h₁,h₂⟩ := budgets hd hc ho τ (ht τ)
    exact Masked.bound p x y c d d₀ j hn r τ h₁ h₂
  choose r ha hb using aux
  suffices h : ∀ τ, (∑ q, Inputs.idealHS2 (fun ρ i a =>
      limitRows (B q) (r q) ρ i a) τ) ≤ (Fintype.card (Aut K):ℝ) *
      (Cross.coeff K j * (n:ℝ))^2 by
    obtain ⟨C,_⟩ := certify D hd (Y:=fun q => limitRows (B q) (r q)) ha h
    exact ⟨C⟩
  intro τ
  refine (sum_le_sum (s:=univ) (fun q _ => (hb q τ).le)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast axis_count T) (sq_nonneg _)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census.certify_mark
