import R68Observation

namespace Erdos366.Rho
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

variable (Z) (I : Sector) (hκ : 0 < κ) (hm : l+1 < m) (hM : L+1 < m+d)
variable (hu : u ≠ 0) (hx : 0 < nu v.resPrime u)
variable (hc : nu v.resPrime u ≤ ceiling v.resPrime (l+1) m)
variable (hC : nu v.resPrime u ≤ ceiling v.resPrime (L+1) (m+d))
variable (hr : 0 ≤ r) (hd : Dual v.resPrime (l+1) α β r (nu v.resPrime u))
variable (hD : Dual v.resPrime (L+1) α γ r (nu v.resPrime u))
include hκ hm hM hu hx hc hC hr hd hD

theorem simple_move (ρ : Down p (l+1) (L+1) d)
    (hb : IsBand b) (hi : SimpleBand p b)
    (hf : Window 0 f) (he : ∀ z, 0 < z → f z ≤ level b (nu v.resPrime u) z) :
    (baseJet Z I (l+1) m α f).pull 0 (red Z E ρ.le) =
      baseJet Z I (L+1) (m+d) α f := by
  have B : Frame Z (l+1) m b := ⟨hκ,hm,hb⟩
  have B' : Frame Z (L+1) (m+d) b := ⟨hκ,hM,hb⟩
  have h := fits_under B ⟨hx.le,hc⟩ hf he
  have h' := fits_under B' ⟨hx.le,hC⟩ hf he
  have ha := read_le Z ρ I α h h'
  have eq := BProbe.eq_of_cap_le ha (by
    rw [BProbe.cap_pull _ _ (red_surj Z E ρ.le),
      real_cap Z B I hu hx hc hr hd hi hf he h, real_cap Z B' I hu hx hC hr hD hi hf he h'])
  rw [base_read I α h,base_read I α h',← BProbe.raw_pull,eq]

theorem pieces_move (ρ : Down p (l+1) (L+1) d) (hb : IsBand b)
    (hf : Window 0 f) (he : ∀ z, 0 < z → f z ≤ level b (nu v.resPrime u) z) :
    (baseJet Z I (l+1) m α f).pull 0 (red Z E ρ.le) =
      baseJet Z I (L+1) (m+d) α f := by
  let P := fun f => (baseJet Z I (l+1) m α f).pull 0 (red Z E ρ.le) =
      baseJet Z I (L+1) (m+d) α f
  refine by_simple (prime_gt v.resPrime) hx.le P ?_ ?_ ?_ hb f hf he
  · intro s hs hi g hg eg
    exact simple_move Z I hκ hm hM hu hx hc hC hr hd hD ρ hs hi hg eg
  · intro g k hg hk eg ek ih ik
    unfold P at *
    rw [base_join Z I hκ hm hu hx hc hr hd hg hk eg ek,Probe.pull_sup,ih,ik,
      base_join Z I hκ hM hu hx hC hr hD hg hk eg ek]
  · intro g k hg hk heq ih
    unfold P at *
    rw [← base_ae Z I _ _ α hκ hg hk heq,← base_ae Z I _ _ α hκ hg hk heq]
    exact ih

end
end Erdos366.Rho
