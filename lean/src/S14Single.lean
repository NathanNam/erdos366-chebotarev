import S14Source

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

theorem single (w : PPlace E v.resPrime) (a : ℝ)
    (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hl : J+n-1 ≤ L) (hm : L < m)
    (hj : j ≤ J) (hb : IsBand b) (hi : SimpleBand ((p:ℝ)^w.val.f) b)
    (hf : Window 0 f) (hs : ∀ᵐ z ∂logHaar, z ∉ b → f z = 0)
    (he : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ min (n:ℝ) ((p:ℝ)^(m-L)) * Real.log p) :
    (arithmetic Z I ι σ a j L m f).cap (up a) =
      BProbe.scale Z.U I (j * ∫ r in b, f r ∂logHaar) := by
  by_cases hj0 : j = 0
  · rw [(profile_laws Z I ι σ a hκ hJ hn hj hl hm hb hf hs he).1.2.2 hj0,
      hj0, Nat.cast_zero,zero_mul,map_zero,Probe.cap,Probe.len_tap]
    exact sub_self _
  have hh := lemma_6_14 Z I ι σ w a ({()} : Finset Unit) (fun _ => j) (fun _ => f)
    hκ (show 1 ≤ j by omega) hn (show j+n-1 ≤ L by omega) hm
    (fun _ _ => le_rfl) hb hi (fun _ _ => hf) (fun _ _ => hs) (fun _ _ => he)
  have ht (k : ℕ) (hk : k ∈ Finset.range j) :
      high (({()} : Finset Unit).filter fun _ => k < j) (fun _ => f) = f := by
    simp [Finset.mem_range.mp hk,high]
  have eq : (∑ k ∈ Finset.range j, ∫ r, high (({()} : Finset Unit).filter fun _ => k < j)
      (fun _ => f) r ∂logHaar) = j * ∫ r in b, f r ∂logHaar := by
    calc
      _ = ∑ _k ∈ Finset.range j, ∫ r, f r ∂logHaar := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [ht k hk]
      _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,band_area hb hs]
  rw [eq] at hh
  simpa only [stack,dite_eq_left (Finset.singleton_nonempty ()),Finset.sup'_singleton] using hh

end
end Erdos366.Sep
