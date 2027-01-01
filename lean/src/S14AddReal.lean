import S14AddHeights
import S14AddLayersSum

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

variable {u : Tilt v.resPrime} {ξ η : (prism v.resPrime).R E} {r : ℝ}

theorem high_real (B : Frame Z (l+1) m b) (I : Sector)
    (hu : u ≠ 0) (hx : 0 < nu v.resPrime u)
    (hc : nu v.resPrime u ≤ ceiling v.resPrime (l+1) m)
    (hr : 0 ≤ r) (hd : Dual v.resPrime (l+1) ξ η r (nu v.resPrime u))
    (S : Finset α) (P : α → BProbe Z.series I (fun i => Over E (T Z (l+1) i)))
    (f : α → ℝ → ℝ)
    (h : ∀ i ∈ S, ∃ k, ∃ hk : Window 0 k,
      ∃ he : ∀ t, 0 < t → k t ≤ level b (nu v.resPrime u) t,
      f i =ᵐ[logHaar] k ∧ P i = pack E I (fits_under B ⟨hx.le,hc⟩ hk he)) :
    Realizes (action Z E (l+1) m) ξ η (S.sup P) (r * ∫ t, high S f t ∂logHaar) := by
  rcases S.eq_empty_or_nonempty with hS|hS
  · subst S
    have h0 := le_bot_iff.mp ((action Z E (l+1) m).ker_le ξ (⊥ : BProbe Z.series I _))
    simp [Realizes,high,h0]
  obtain ⟨k,hk,he,hfk,hpk⟩ := high_pack Z B I ⟨hx.le,hc⟩ S P f h hS
  rw [hpk,integral_congr_ae hfk]
  exact limit_realizes B I hu hx hc hr hd hk he

theorem exact_family (E : Type) [Field E] [NumberField E] (B : Frame Z (l+1) m b)
    (I : Sector) (hx : X ∈ Icc 0 (ceiling v.resPrime (l+1) m))
    (S : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ i ∈ S, Window 0 (f i))
    (hs : ∀ i ∈ S, ∀ᵐ t ∂logHaar, t ∉ b → f i t = 0)
    (he : ∀ i ∈ S, ∀ᵐ t ∂logHaar, t ∈ b → t * f i t ≤ X) :
    ∃ P : α → BProbe Z.series I (fun i => Over E (T Z (l+1) i)), ∀ i ∈ S,
      unshifted Z E (l+1) m I (f i) = (P i).raw ∧
      ∃ k, ∃ hk : Window 0 k, ∃ hd : ∀ t, 0 < t → k t ≤ level b X t,
        f i =ᵐ[logHaar] k ∧ P i = pack E I (fits_under B hx hk hd) := by
  classical
  choose k hk hd hfk using fun i hi => clipped B.band hx.1 (hf i hi) (hs i hi) (he i hi)
  refine ⟨fun i => if hi : i ∈ S then pack E I (fits_under B hx (hk i hi) (hd i hi))
    else ⊥,?_⟩
  intro i hi
  simp only [dite_eq_left hi]
  exact ⟨unshifted_ae Z E _ _ I B.pos (hf i hi) (hk i hi) (hfk i hi),
    k i hi,hk i hi,hd i hi,hfk i hi,rfl⟩

end
end Erdos366.Sep
