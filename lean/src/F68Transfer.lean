import F68Align
import F68ResidExists
import F68SharpBand

namespace Erdos366.Frob
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 140000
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

variable {i : ℕ} {Y : ℝ}

/-- Outside the prescribed band a profile has height zero. -/
theorem global_bound (hX : 0 ≤ X)
    (hs : ∀ᵐ z ∂logHaar, z ∉ b → f z = 0)
    (hb : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ X) :
    ∀ᵐ z ∂logHaar, z * f z ≤ X := by
  filter_upwards [hs,hb] with z hz hw
  by_cases h : z ∈ b
  · exact hw h
  · rwa [hz h,mul_zero]

theorem rescaled (q : Nat.Primes)
    (hf : Admissible (liftedBand ((q.val:ℝ)^i) b) (top q n L m) f) :
    Admissible b (top q n L m) (fun z => f ((q.val:ℝ)^i * z)) := by
  have hp : 0 < (q.val:ℝ)^i := pow_pos (zero_lt_one.trans (prime_gt _)) _
  refine ⟨hf.1.dilate hp,?_,?_⟩
  · filter_upwards [scaled_ae hp hf.2.1] with z hz h using hz ((lifted_mem (b := b) (z := z) hp).not.mpr h)
  · have he := global_bound (b := liftedBand ((q.val:ℝ)^i) b) (f := f) (top_nonneg q n L m) hf.2.1 hf.2.2
    exact (down_precision q i he).mono fun _ h _ => h

variable (Z) (I : Sector) [IsGalois ℚ E]
variable (ι : E →+* ℂ_[v.resPrime]) (σ τ : Gal(E/ℚ))

theorem transfer (w : PPlace E v.resPrime)
    (hι : PPlace.ofHom v.resPrime ι = w) (hσ : IsArithFrobAt ℤ σ w.val.asIdeal)
    (a : ℝ) (hκ : 0 < κ) (hi : 1 ≤ i) (hk : 1 ≤ k) (hkj : k ≤ j)
    (hj : j ≤ J) (hn : 1 ≤ n) (hl : J+n-1 ≤ L) (hm : L < m)
    (hf : Window 0 f)
    (he : ∀ᵐ z ∂logHaar, z * f z ≤ top v.resPrime n L m)
    (hd : ∀ᵐ z ∂logHaar, z * f z ≤ ((j-k+1:ℕ):ℝ) * (Real.log p / w.val.e)) :
    let V := arithmetic Z I ι (σ^i * τ) a k L m f
    let U := arithmetic Z I ι τ a j L m (fun z => f ((p:ℝ)^i*z))
    V ≤ U ∧ (k = j → V = U) :=
  at_contact (X := Real.log p / w.val.e) Z I ι (σ^i * τ) τ a hi hκ (hk.trans (hkj.trans hj)) hn hk hkj hj hl hm hf he
    (frob_contact_at (v := v) ι σ τ w hι hσ hi) hd

end
end Erdos366.Frob
