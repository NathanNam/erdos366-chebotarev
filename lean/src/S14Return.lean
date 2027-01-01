import S14Arrange
import S14Totals
import S14PackFinal
import S14Choose

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}

open Erdos366.Rho
variable {α' β' : Type*}

variable {q : ℝ} {F : β' → ℝ → ℝ} {D : Finset β'}

variable [IsGalois ℚ E]
variable (Z) (I : Sector) (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
variable {S : Finset ℤ}

theorem layers (w : PPlace E v.resPrime) (a : ℝ) (o : β' → ℕ)
    (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hl : J+n-1 ≤ l+1) (hM : l+1 < M)
    (ho : ∀ y ∈ D, o y ≤ J) (hb : IsBand b) (hi : SimpleBand ((p:ℝ)^w.val.f) b)
    (hf : ∀ y ∈ D, Admissible b (top v.resPrime n (l+1) M) (F y)) :
    (stack (up a) D fun y => arithmetic Z I ι σ a (o y) (l+1) M (F y)).cap (up a) =
      BProbe.scale Z.U I (∑ k ∈ Finset.range J,
        ∫ r, high (D.filter fun y => k < o y) F r ∂logHaar) := by
  have hq := prime_gt v.resPrime
  obtain ⟨S,hS,hc⟩ := band_cover hq hb
  obtain ⟨m,hm,hk⟩ := choose_index _ hq n (l+1) S
  let g := branchOf (v := v) ι σ
  let U := fun y i => literalJet Z I (l+1) m
    ((slotXi (prism v.resPrime) i g) ^ o y) (up a) (slice p i (F y))
  have hstack : (stack (up a) D fun y => arithmetic Z I ι σ a (o y) (l+1) M (F y)) =
      stack (up a) S (fun i => stack (up a) D fun y => U y i) := by
    rw [← stack_swap (up a) hS D U]
    apply stack_congr
    exact fun y hy => rearrange Z I ι σ a hκ hJ hn (ho y hy) hl hM hb (hf y hy) hS hc hk
  have HE (i : ℤ) (hi' : i ∈ S) (y : β') (hy : y ∈ D) :
      ∀ᵐ z ∂logHaar, z ∈ Ico (1:ℝ) p →
      z * slice p i (F y) z ≤ ceiling v.resPrime (l+1) m ∧
      (p:ℝ)^i * (z * slice p i (F y) z) ≤ (n:ℝ) * Real.log p := by
    obtain ⟨k,hk',hl',hen⟩ := hk i hi'
    exact zoom_bounds v.resPrime i hm hl' hk' hen (hf y hy)
  rw [hstack,← total_area hq hb (top_nonneg _ _ _ _) hf o J hS hc]
  refine packed_slots Z w (⟨hκ,hm,base_band hq⟩ : Frame Z (l+1) m (Ico 1 (p:ℝ)))
    I (up a) g S (fun _ => D) (fun _ => o) (fun i y => slice p i (F y))
    hJ hn hl (fun _ _ => ho) (base_simple hq) ?_ ?_ ?_ ?_ ?_
  · filter_upwards [slice_disjoint hq w.val.f hi hf] with z hz using
      fun i _ j _ => hz i j
  · exact fun i _ y hy => slice_window hq i (hf y hy).1
  · exact fun _ _ _ _ => Eventually.of_forall fun _ h => indicator_of_notMem h _
  · exact fun i h y hy => (HE i h y hy).mono fun _ H hx => (H hx).1
  · exact fun i h y hy => (HE i h y hy).mono fun _ H hx => (H hx).2

end
end Erdos366.Sep
