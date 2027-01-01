import SK377Cert
import SK376End
import SK169General

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Global366.SlotEnergy.Component
open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

open Global366.SlotEnergy.Component.Splice Global366.SlotEnergy.Component.Splice.Cross
open Census Masked LiftChain NumberField Finset Interlace
variable {K : Type} [Field K] [NumberField K] {M j : ℕ}

open Matrix Chain Volume SymStep Ortho Net
open scoped ComplexConjugate
set_option maxHeartbeats 7400000
theorem mark377 (T : Slots K M) (x y : K) (hy : y ≠ 0)
    (σ : K →+* ℂ) (d₀ : Listing (Aut K))
    (he : Even n) (hn : 1 ≤ n) (hj : 0 < j) (s : Option (Move K n j) → ℕ)
    (hs : ∀ a b, s a = s b ↔ compact374 T a = compact374 T b)
    (ho : ∀ c d : K, x*d-y*c = 1 → ∀ q : Axis T,
      let A := Net.component x y c d n j d₀ (mask T (rep q))
      ∃ I : Index T q A j, ∀ i l, A.r i ≤ A.r l → s (i.map I.col) ≤ s (l.map I.col)) :
    ∃ C : Certified T x y n j, ∀ l, consecutive375 T (C.F l).r := by
  obtain ⟨c,d,hd,ht⟩ := Cross.small_general (x := x) hy n
  let B := fun q : Axis T => Net.component x y c d n j d₀ (mask T (rep q))
  choose I hI using ho c d hd
  obtain ⟨D,hD⟩ := fit376 T B I hj
    (fun q => (Net.all_events hd (ownerProfile T q) label d₀ hj he).1) s hs hI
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
    obtain ⟨C,_,_,hC⟩ := certify377 D hD hd (Y:=fun q => limitRows (B q) (r q)) ha h
    exact ⟨C,hC⟩
  intro τ
  refine (sum_le_sum (s:=univ) (fun q _ => (hb q τ).le)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast axis_count T) (sq_nonneg _)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mark377
