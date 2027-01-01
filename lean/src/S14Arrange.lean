import S14Zoom
import S14Pieces
import S14Merge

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

theorem rearrange (a : ℝ) (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hj : j ≤ J)
    (hl : J+n-1 ≤ l+1) (hM : l+1 < M) (hb : IsBand b)
    (hf : Admissible b (top v.resPrime n (l+1) M) f)
    (hS : S.Nonempty) (hc : ∀ x ∈ b, ∃ i ∈ S, x ∈ Ico ((p:ℝ)^i) ((p:ℝ)^(i+1 : ℤ)))
    (hm : ∀ i ∈ S, ∃ k : ℕ, (k:ℤ) = (m:ℤ)+i ∧ l+1 < k ∧ (n:ℝ) ≤ (p:ℝ)^(k-(l+1))) :
    arithmetic Z I ι σ a j (l+1) M f =
    stack (up a) S fun i =>
      literalJet Z I (l+1) m ((slotXi (prism v.resPrime) i (branchOf (v := v) ι σ))^j)
        (up a) (slice p i f) := by
  have hp := prime_gt v.resPrime
  have hx := top_nonneg v.resPrime n (l+1) M
  have cut (i : ℤ) (_ : i ∈ S) := hf.cut hx hp i
  have hu := high_ok hb hx cut
  have he := recover_profile hS hf hc
  have hsame : arithmetic Z I ι σ a j (l+1) M f =
      arithmetic Z I ι σ a j (l+1) M (high S fun i => piece p i f) := by
    unfold arithmetic
    rw [base_shift,base_shift,base_ae Z I _ _ _ hκ hf.1 hu.1 he]
  rw [hsame,merge Z I ι σ a hκ hJ hn hj hl hM hb hS cut]
  apply stack_congr
  intro i hi
  obtain ⟨k,hk,hk',hn'⟩ := hm i hi
  have h := cut i hi
  rw [slice_eq hp i f]
  exact alignment Z I ι σ a i hk hκ hJ hn hj hl hM hk' hb h.1 h.2.1 h.2.2
    (more_energy _ hn' h).2.2

end
end Erdos366.Sep
