import S14AddCombined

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
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles

open Erdos366.Jets Erdos366.Action Erdos366.Cyclic Erdos366.Rho
variable {E : Type} [Field E] [NumberField E] {l m : ℕ} {b : Set ℝ}
variable (Z : ScaledModel v κ)

variable {α : Type*} {X : ℝ}


theorem pack_meet_zero (E : Type) [Field E] [NumberField E] (I : Sector)
    (hκ : 0 < κ) (f g : ℝ → ℝ) (wf : Window 0 f) (wg : Window 0 g)
    (hf : Fits Z (l+1) (zoomed v.resPrime κ m f))
    (hg : Fits Z (l+1) (zoomed v.resPrime κ m g))
    (hd : ∀ r, 0 < r → min (f r) (g r) = 0) :
    pack E I hf ⊓ pack E I hg = ⊥ := by
  have hj : Fits Z (l+1) (zoomed v.resPrime κ m (f ⊔ g)) := join_fit hf hg
  have he : pack E I hj = pack E I hf ⊔ pack E I hg := by
    unfold pack
    rw [← join_multi,← join_master]
    rfl
  have hadd : (pack E I hf ⊔ pack E I hg).cap =
      (pack E I hf).cap + (pack E I hg).cap := by
    rw [← he,pack_cap E I hκ,pack_cap E I hκ,pack_cap E I hκ,integral_join wf wg hd]
    ring
  apply BProbe.cap_eq_zero.mp
  exact add_left_cancel ((BProbe.cap_modular _ _).trans (hadd.symm.trans (add_zero _).symm))

theorem block_meet_zero {s t : Set ℝ} (E : Type) [Field E] [NumberField E]
    (B : Frame Z (l+1) m s) (B' : Frame Z (l+1) m t) (I : Sector)
    (hx : X ∈ Icc 0 (ceiling v.resPrime (l+1) m))
    (hd : Disjoint s t) :
    multi Z E (block B I hx) ⊓ multi Z E (block B' I hx) = ⊥ := by
  have wf := level_window B.band hx.1
  have wg := level_window B'.band hx.1
  refine pack_meet_zero Z (l := l) (m := m) E I B.pos _ _ wf wg (fit B hx) (fit B' hx) ?_
  intro r hr
  by_cases hs : r ∈ s
  · have ht : r ∉ t := fun h => Set.disjoint_left.mp hd hs h
    rw [min_eq_right (show level t X r ≤ level s X r by
      rw [level,indicator_of_notMem ht]; exact wf.le hr),level,indicator_of_notMem ht]
  · rw [min_eq_left (show level s X r ≤ level t X r by
      rw [level,indicator_of_notMem hs]; exact wg.le hr),level,indicator_of_notMem hs]

theorem covered (E : Type) [Field E] [NumberField E] (B : Frame Z (l+1) m b) (I : Sector)
    {f : ℝ → ℝ} {P : BProbe Z.series I (fun i => Over E (T Z (l+1) i))}
    (hP : unshifted Z E (l+1) m I f = P.raw)
    (hf : Window 0 f)
    (hs : ∀ᵐ t ∂logHaar, t ∉ b → f t = 0)
    (he : ∀ᵐ t ∂logHaar, t ∈ b → t * f t ≤ ceiling v.resPrime (l+1) m) :
    P ≤ multi Z E (block B I (ceiling_end _ _ _)) := by
  have h := ceiling_end v.resPrime (l+1) m
  obtain ⟨k,hk,hk',heq⟩ := clipped B.band h.1 hf hs he
  have eq : P = pack E I (fits_under B h hk hk') :=
    BProbe.raw_injective (hP.symm.trans (unshifted_ae Z E _ _ I B.pos hf hk heq))
  rw [eq]
  exact dominated Z E B I h _ hk'

end
end Erdos366.Sep
