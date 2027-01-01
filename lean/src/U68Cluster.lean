import U68Guard
import U68Stack

namespace Erdos366.Product
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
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
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob Erdos366.Tile
open Erdos366.Raise
open scoped Topology
variable {D : Type} [Finite D] [Nonempty D]

variable (Z) (I : Sector) [IsGalois ℚ E] (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
local notation "G" => branchOf (v := v) ι σ
variable {T : ℝ}

variable {β : Type}
theorem cluster (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hl : J+n-1 ≤ L)
    (hm : L < m) (hj : j ≤ J) (hb : IsBand b)
    (hi : SimpleBand ((p:ℝ)^(Tile.place G).f) b)
    (hu : ∀ᵐ z ∂logHaar, ∃ i : ℤ, ((p:ℝ)^(Tile.place G).f)^i*z ∈ b)
    (ht : 0 ≤ T) (he : ∀ᵐ z ∂logHaar, z ∈ b → z*T ≤ top v.resPrime n L m)
    (S : Finset β) (o : β → ℕ) (F : β → ℝ → ℝ)
    (ho : ∀ r ∈ S, o r ≤ j) (hf : ∀ r ∈ S, Window 0 (F r))
    (hs : ∀ r ∈ S, ∀ᵐ z ∂logHaar, z ∉ b → F r z = 0)
    (hd : ∀ r ∈ S, ∀ᵐ z ∂logHaar, z ∈ b → F r z ≤ T) :
    let P := arithmetic Z I ι σ 0 j L m (rise 0 T b)
    let Q := stack 0 S fun r => arithmetic Z I ι σ 0 (o r) L m (F r)
    (Probe.tap 0 ≤ Q ∧ Q ≤ P) ∧
    Q.cap 0 = Asymptotic.const Z.U (I.mass * ∑ k ∈ Finset.range j,
      ∫ z, high (S.filter fun r => k < o r) F z ∂logHaar) ∧
    P.cap 0 = Asymptotic.const Z.U (I.mass * T * Real.log (Nat.card (Alphabet G j))) := by

  intro P Q
  have hh := fun r hr => guard_jet Z I ι σ hκ hJ hn hl hm hj (ho r hr) hb ht he
    (hf r hr) (hs r hr) (hd r hr)
  have hr := rect_ok ht hb he
  refine ⟨stack_interval S _ P (tap_floor Z I ι σ _ _ _ _)
    (fun _ _ => tap_floor Z I ι σ _ _ _ _) (fun r e => (hh r e).2),?_,?_⟩
  · have h := lemma_6_14 Z I ι σ (PPlace.ofHom v.resPrime G) 0 S o F
      hκ hJ hn hl hm (fun r e => (ho r e).trans hj) hb hi hf hs (fun r e => (hh r e).1.2.2)
    rw [up_zero,BProbe.scale_apply] at h
    refine h.trans (congrArg (fun s => Asymptotic.const Z.U (I.mass*s)) ?_)
    symm
    refine Finset.sum_subset (Finset.range_mono hj) ?_
    intro k _ hk
    rw [above_max S o F ho (le_of_not_gt (fun l => hk (Finset.mem_range.mpr l)))]
    simp
  · have h := Sep.single Z I ι σ (PPlace.ofHom v.resPrime G) 0
      hκ hJ hn hl hm hj hb hi hr.1 hr.2.1 hr.2.2
    rw [Tile.full_area (v := v) G hb hi hu (rect_data ht hb).2.2,
      BProbe.scale_apply,up_zero] at h
    rw [alphabet_card,Nat.cast_pow,Nat.cast_pow,Real.log_pow _ j]
    refine h.trans (congrArg (Asymptotic.const Z.U) ?_)
    ring

end
end Erdos366.Product
