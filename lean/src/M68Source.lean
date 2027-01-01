import M68Read

namespace Erdos366.Gate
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

variable {I₁ I₂ O : Sector} {C : Cut} {s t : Set ℝ}
  {h : ℝ → ℝ} {a : ℝ} {j₁ j₂ : ℕ}

variable (Z) [IsGalois ℚ E] (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
  (a : ℝ)

/-- Theorem 6.8(iv), including representatives, all orders, and fragments. -/
theorem products (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n)
    (hj : j₁+j₂ ≤ J) (hL : J+n-1 ≤ L) (hm : L < m)
    (h₁ : I₁ ≤ C.I) (h₂ : I₂ ≤ C.I) (hd : Between I₁ I₂ C.J)
    (hs : IsBand s) (ht : IsBand t) (hb : IsBand b)
    (hf : Admissible s (top v.resPrime n L m) f)
    (hg : Admissible t (top v.resPrime n L m) g)
    (hh : Admissible b (top v.resPrime n L m) h)
    (he : Prices I₁ I₂ C.J b j₁ j₂ f g h)
    (Ω : World Z.series) (x y : Ω.Val (fun _ => ModO E (p^L)))
    (hx : Ω.Has (arithmetic Z I₁ ι σ a j₁ L m f) x)
    (hy : Ω.Has (arithmetic Z I₂ ι σ a j₂ L m g) y) :
    Output Z ι σ a C (j₁+j₂) L m h Ω (x*y) := by
  have ho := focused Z ι σ a hκ hJ hn hj hL hm h₁ h₂ hd hs ht hb hf hg hh he Ω x y hx hy
  refine ⟨ho,deliver (C := C) ?_ ho _ (upper_essSup Z C.J ι σ a (j₁+j₂) L m hκ hh.1)⟩
  exact Probe.tap_le_pull _ _ _

/-- Lines 6840–6842, constant tops, using original bands at each input. -/
theorem constant_products (u u₂ w : ℝ) (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n)
    (hj : j₁+j₂ ≤ J) (hL : J+n-1 ≤ L) (hm : L < m)
    (h₁ : I₁ ≤ C.I) (h₂ : I₂ ≤ C.I) (hd : Between I₁ I₂ C.J)
    (hs : IsBand s) (ht : IsBand t) (hb : IsBand b)
    (hf : Admissible s (top v.resPrime n L m) (rise 0 (u-a) s))
    (hg : Admissible t (top v.resPrime n L m) (rise 0 (u₂-a) t))
    (hh : Admissible b (top v.resPrime n L m) (rise 0 (w-a) b))
    (he : ∀ r₁ r₂, Shares I₁ I₂ C.J r₁ r₂ → ∀ z ∈ b,
      (0 < j₁ → r₁*z ∈ s ∧ w-a ≤ r₁*(u-a)) ∧
      (0 < j₂ → r₂*z ∈ t ∧ w-a ≤ r₂*(u₂-a)))
    (Ω : World Z.series) (x y : Ω.Val (fun _ => ModO E (p^L)))
    (hx : Ω.Has (arithmetic Z I₁ ι σ a j₁ L m (rise 0 (u-a) s)) x)
    (hy : Ω.Has (arithmetic Z I₂ ι σ a j₂ L m (rise 0 (u₂-a) t)) y) :
    Output Z ι σ a C (j₁+j₂) L m (rise 0 (w-a) b) Ω (x*y) := by
  refine products Z ι σ a hκ hJ hn hj hL hm h₁ h₂ hd hs ht hb hf hg hh ?_ Ω x y hx hy
  exact ⟨_,_,_,hf.1.toRadial,hg.1.toRadial,hh.1.toRadial,EventuallyEq.rfl,EventuallyEq.rfl,
    EventuallyEq.rfl,fun h => flat_left hb (fun _ _ e _ hz => (he _ _ e _ hz).1 h),
    fun h => flat_left hb (fun _ _ e _ hz => (he _ _ (shares_swap e) _ hz).2 h)⟩

end
end Erdos366.Gate
