import T68Kernel
import T68Ideal
import F68Supply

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

variable (Z) (I : Sector) [IsGalois ℚ E] (G : Fontaine.Branch v.resPrime E)

omit [IsGalois ℚ E] in
theorem low_bound (hn : 1 ≤ n) (L m : ℕ) :
    Real.log p / (place G).e ≤ min (n:ℝ) ((p:ℝ)^(m-L)) * Real.log p := by
  have hp := (log_prime_pos v.resPrime).le
  have he : (1:ℝ) ≤ (place G).e := by exact_mod_cast (place G).e_pos
  exact (div_le_self hp he).trans
    (le_mul_of_one_le_left hp (le_min (by exact_mod_cast hn) (one_le_pow₀ (prime_gt _).le)))

/-- The full reduction kernel, tested on every world. -/
theorem kernel_read (hκ : 0 < κ) (hm : L < m) (hL : 0 < L) (hj : j ≤ (place G).e * L)
    (hf : Window 0 f)
    (hd : ∀ᵐ z ∂logHaar, z*f z ≤ Real.log p / (place G).e)
    (W : World Z.series) (x : W.Val (fun _ => ModO E (p^L)))
    (hx : W.Has (Probe.tap 0 : Probe Z.series I _) x)
    (hx0 : ∀ i w, project G hj (x i w) = 0) :
    W.Has (baseJet Z I L m (monomial v.resPrime G j) f) x := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  obtain ⟨z,hz,hν,hr⟩ := attained G
  have ht : nu v.resPrime z ∈ Icc 0 (ceiling v.resPrime (l+1) m) :=
    ⟨height_nonneg _ z,hν.le.trans ((low_bound G (le_refl 1) (l+1) m).trans
      (mul_le_mul_of_nonneg_right (min_le_right ..) (log_prime_pos _).le))⟩
  let B : Frame Z (l+1) m {w | 0 < w ∧ f w ≠ 0} := ⟨hκ,hm,hf.band⟩
  have hs : ∀ᵐ w ∂logHaar, w ∉ {u | 0 < u ∧ f u ≠ 0} → f w = 0 := by
    filter_upwards [logHaar_ae_pos] with w hw h using Classical.byContradiction fun ha => h ⟨hw,ha⟩
  have hb : ∀ᵐ w ∂logHaar, w ∈ {u | 0 < u ∧ f u ≠ 0} → w * f w ≤ nu v.resPrime z := by
    filter_upwards [hd] with w hw _ using hw.trans_eq hν.symm
  obtain ⟨f',hf',hf₁,hf₂⟩ := clipped hf.band (height_nonneg _ z) hf hs hb
  have hfit := fits_under B ht hf' hf₁
  have hsub := dominated Z E B I ht hfit hf₁
  have hcut := reverse_ann _ hsub (block_cut Z E B I hz ht)
  rw [base_ae Z I _ _ _ hκ hf hf' hf₂,base_read I _ hfit]
  refine free_kernel Z I G ((action Z E (l+1) m).ker (monomial v.resPrime G j)
    (pack E I hfit)) m hj ?_ W x hx hx0
  intro a ha
  exact kill_pair _ _ (monomial v.resPrime G j) _ hcut (integer_in_pair G hr a ha)

end
end Erdos366.Tile
