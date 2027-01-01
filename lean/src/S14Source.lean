import S14Return
import S14Contact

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

/-- Spectral Lemma 6.14, 7384–7392. Layer k+1 uses all orders strictly
above k, with zero for the empty maximum. The higher layers vanish. -/
theorem lemma_6_14 (w : PPlace E v.resPrime) (a : ℝ)
    (D : Finset β') (o : β' → ℕ) (f : β' → ℝ → ℝ)
    (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hl : J+n-1 ≤ L) (hm : L < m)
    (ho : ∀ y ∈ D, o y ≤ J) (hb : IsBand b) (hi : SimpleBand ((p:ℝ)^w.val.f) b)
    (hf : ∀ y ∈ D, Window 0 (f y))
    (hs : ∀ y ∈ D, ∀ᵐ z ∂logHaar, z ∉ b → f y z = 0)
    (he : ∀ y ∈ D, ∀ᵐ z ∂logHaar, z ∈ b →
      z * f y z ≤ min (n:ℝ) ((p:ℝ)^(m-L)) * Real.log p) :
    (stack (up a) D fun y => arithmetic Z I ι σ a (o y) L m (f y)).cap (up a) =
      BProbe.scale Z.U I (∑ k ∈ Finset.range J,
        ∫ r, high (D.filter fun y => k < o y) f r ∂logHaar) := by
  cases L with
  | zero => omega
  | succ l =>
    exact layers Z I ι σ w a o hκ hJ hn hl hm ho hb hi
      (fun y hy => ⟨hf y hy,hs y hy,he y hy⟩)

theorem above_max (D : Finset β') (o : β' → ℕ) (f : β' → ℝ → ℝ)
    (ho : ∀ y ∈ D, o y ≤ J) (hk : J ≤ k) :
    high (D.filter fun y => k < o y) f = 0 := by
  have hh : D.filter (fun y => k < o y) = ∅ := Finset.filter_eq_empty_iff.mpr
    fun y hy => not_lt.mpr ((ho y hy).trans hk)
  rw [hh,high,dite_eq_right Finset.not_nonempty_empty]

end
end Erdos366.Sep
