import AI21End

namespace Erdos366.HeadBlock
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
open Erdos366.Cells
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type} {m : ℕ}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val
open Erdos366.Scalar
variable (t : ℝ)

variable (pos : β → Fin m)

open Erdos366.Depth
open Erdos366.Primary Erdos366.BlockFlag
open Erdos366.Fibres
open scoped TensorProduct
variable [Fintype β] {k : ℕ}
open Erdos366.GraphLift
variable {γ : Type} [Fintype γ] (D : Fin m → Fin k → 𝓞 E)
  (w : Fin k → ℝ) (a : ℝ) (sep : Separate A g pos)
local notation "π₀" => layout m k
local notation "w₀" => (fun j => a + w j)
local notation "g₀" => (tag (v := v) e g)

variable (B : Mat k (Local v.resPrime E)) (hB : IsUnit B)
  (R : Mat k (𝓞 E)) (hR : IsUnit R)
local notation "φ₁" => (Transport.coeff v.resPrime E)
variable (tables : (E →+* ℂ_[v.resPrime]) → Table A q γ E k)

/-- One real lower bound for the earlier depth with both flags, followed
by simultaneous admissible choices for every positive multiplier. -/
theorem ready (hw : ∀ j, 0 ≤ a + w j) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t ≥ t₀, (∀ j, a+w j ≤ t) ∧
      ∃ (cut : ℕ) (C : ℝ), 0 < cut ∧ t < C ∧
      OneAt A g q t pos D w a sep B hB R hR tables cut C ∧
      ∀ P : ℕ, ∀ [NeZero P], ∃ H : ℝ, t < H ∧ High v.resPrime C P H ∧
      ∀ s ≥ cut, ∃ L > s, ∃ d₀ > L, ∀ d ≥ d₀,
      ∀ (e : E →+* ℂ_[v.resPrime]) {κ : ℝ} (Z : ScaledModel v κ) (I : Sector), 0 < κ →
      ∀ (b : ℝ) (U : List β), (∀ i, i ∈ U) →
        ∃ hs : p^s ∣ p^L, BothCosts Z I A e g q L d P b U H t pos D w a sep (tables e)
          B hB R hR C s (dvd_refl (p^L)) hs := by
  obtain ⟨M,hM,hm⟩ := first_block A g q pos D sep B hB R hR tables
  obtain ⟨W,hW⟩ := (finite_range (fun j => a+w j)).bddAbove
  refine ⟨max 0 (M+W),le_max_left _ _,?_⟩
  intro t ht
  have ht' := (le_max_left _ _).trans ht
  have hg : ∀ j, M ≤ t - (a+w j) := fun j =>
    le_sub_iff_add_le.mpr ((add_le_add_right (hW (mem_range_self j)) M).trans
      ((le_max_right _ _).trans ht))
  obtain ⟨cut,C,hc,hC,hh⟩ := hm w a hw t ht' hg
  refine ⟨fun j => sub_nonneg.mp (hM.trans (hg j)),cut,C,hc,hC,hh,?_⟩
  intro P hP
  let H := C * (1 + (-Real.log ‖(P:ℂ_[v.resPrime])‖)) + 1
  have high : High v.resPrime C P H := lt_add_one _
  have hHt := above_t ht' hC high
  obtain ⟨l,_,hl⟩ := hh H hHt.le
  refine ⟨H,hHt,high,?_⟩
  intro s hs
  let L := max l (s+1)
  have hL : s < L := Nat.lt_succ_self s |>.trans_le (le_max_right ..)
  obtain ⟨d₀,hd₀,hf⟩ := hl L (le_max_left ..)
  refine ⟨L,hL,d₀,hd₀,?_⟩
  intro d hd e κ Z I hκ b U hu
  have has := pow_dvd_pow p hL.le
  exact ⟨has,hf d hd e Z I hκ b U hu s hs P (p^L)
    (Nat.factorization_pow_self v.resPrime.property) has⟩

end
end Erdos366.HeadBlock
