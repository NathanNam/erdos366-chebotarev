import T68Reduction
import T68Full

namespace Erdos366.Tile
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
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob

variable (Z) (I : Sector) (G : Fontaine.Branch v.resPrime E)

def pullTap (hj : j ≤ (place G).e * L) (a t : ℝ) :
    Probe Z.series I (fun _ => ModO E (p^L)) :=
  (Probe.tap (up t)).pull (up a) (fun _ => (project G hj).toAddMonoidHom)

theorem tap_size (hj : j ≤ (place G).e * L) {t : ℝ} (ht : 0 ≤ t) :
    (pullTap Z I G hj 0 t).len =
      BProbe.scale Z.U I (j * (t * Real.log ((p:ℝ)^(place G).f))) := by
  rw [pullTap,up_zero,← Probe.cap_zero,Probe.cap_pull_of_surjective
    (L := Z.series) (I := I) (X := fun _ => ModO E (p^L)) (Y := fun _ => Alphabet G j)
    (a := 0) (fun _ => (project G hj).toAddMonoidHom) (Probe.tap (up t))
    (Probe.tap_mono (by simp [ht])) (Eventually.of_forall fun _ => project_onto G hj),
    Probe.cap_zero,Probe.len_tap,Asymptotic.mk_const,BProbe.scale_apply,
    Sector.dot_up,alphabet_card,Nat.cast_pow,Nat.cast_pow,Real.log_pow _ j]
  congr 1
  ring

theorem full_area {t : ℝ} (hb : IsBand b) (hi : SimpleBand ((p:ℝ)^(place G).f) b)
    (hu : ∀ᵐ z ∂logHaar, ∃ i : ℤ, ((p:ℝ)^(place G).f)^i*z ∈ b)
    (hc : ∀ᵐ z ∂logHaar, z ∈ b → f z = t) :
    (∫ z in b, f z ∂logHaar) = t * Real.log ((p:ℝ)^(place G).f) := by
  have hq := one_lt_pow₀ (prime_gt v.resPrime) (place G).f_pos.ne'
  refine Eq.trans ?_ (full_integral hq hb hi hu t)
  exact integral_congr_ae ((ae_restrict_iff' hb.measurable).mpr hc)

end
end Erdos366.Tile
