import Y69Raw
import Y69Shift

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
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
variable {E : Type} [Field E] [NumberField E] {n l m j k : ℕ} {b : Set ℝ}
variable {Z} (B : Frame Z (l+1) m b)
variable {s t : ℤ} {g h : Fontaine.Branch v.resPrime E}
variable {u d : Tilt v.resPrime}

variable {α β : (prism v.resPrime).R E} {rate X : ℝ}

theorem forget_fit (E : Type) [Field E] [NumberField E] (I : Sector)
    (h : Fits Z n (zoomed v.resPrime κ m f)) :
    unshifted Z E n m I f = (pack E I h).raw := rfl

include B in
theorem arbitrary (I : Sector) (hu : u ≠ 0)
    (hx : 0 < nu v.resPrime u) (hc : nu v.resPrime u ≤ ceiling v.resPrime (l+1) m)
    (hr : 0 ≤ rate) (h : Dual v.resPrime (l+1) α β rate (nu v.resPrime u))
    (a : Plane) (hf : Window 0 f) (hs : ∀ᵐ r ∂logHaar, r ∉ b → f r = 0)
    (he : ∀ᵐ r ∂logHaar, r ∈ b → r * f r ≤ nu v.resPrime u) :
    let M := (unshifted Z E (l+1) m I f).shift a
    let C := action Z E (l+1) m
    let G := M.transfer (C.act α) (Probe.tap a)
    G = M.pull a (C.act β) ∧
    G.cap a = BProbe.scale Z.U I (rate * ∫ r in b, f r ∂logHaar) := by
  obtain ⟨k,hk,hb,heq⟩ := clipped B.band hx.le hf hs he
  have hh := limit_realizes B I hu hx hc hr h hk hb
  dsimp only
  rw [unshifted_ae Z E _ _ I B.pos hf hk heq,← band_area B.band hs,integral_congr_ae heq,
    forget_fit E I (fits_under B ⟨hx.le,hc⟩ hk hb)]
  exact lift_floor _ _ _ a hh

variable [IsGalois ℚ E]

theorem uniform (Z : ScaledModel v κ) (hκ : 0 < κ) (s : ℤ)
    (g : Fontaine.Branch v.resPrime E) (hu : u ≠ 0) (hx : 0 < nu v.resPrime u)
    (he : (p:ℝ)^s * nu v.resPrime u ≤ (n:ℝ) * Real.log p)
    (hm : l+1 < m) (hl : j+n-1 ≤ l+1)
    (hc : nu v.resPrime u ≤ ceiling v.resPrime (l+1) m) :
    ∃ η : (prism v.resPrime).R E, ∀ (I : Sector) (a : Plane) (b : Set ℝ), IsBand b →
      ∀ f, Window 0 f → (∀ᵐ r ∂logHaar, r ∉ b → f r = 0) →
      (∀ᵐ r ∂logHaar, r ∈ b → r * f r ≤ nu v.resPrime u) →
      let M := (unshifted Z E (l+1) m I f).shift a
      let C := action Z E (l+1) m
      let G := M.transfer (C.act ((slotXi (prism v.resPrime) s g)^j)) (Probe.tap a)
      G = M.pull a (C.act η) ∧
      G.cap a = BProbe.scale Z.U I (j * ∫ r in b, f r ∂logHaar) := by
  obtain ⟨η,hd⟩ := paired_series s g hu he hl
  exact ⟨η,fun I a b hb _ hf hs he' =>
    arbitrary (Z := Z) ⟨hκ,hm,hb⟩ I hu hx hc (Nat.cast_nonneg j) hd a hf hs he'⟩

end
end Erdos366.Cyclic
