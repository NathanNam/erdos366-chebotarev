import Y69Tile
import Y69Grid
import Y69Join

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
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

def zoomed (q : Nat.Primes) (κ : ℝ) (m : ℕ) (f : ℝ → ℝ) :=
  fun r => f (((q.val:ℝ)^m / κ)*r)

def pack (E : Type) [Field E] [NumberField E] (I : Sector)
    (h : Fits Z n (zoomed v.resPrime κ m f)) :=
  multi Z E (master Z I h)

theorem pack_cap (E : Type) [Field E] [NumberField E] (I : Sector) (hκ : 0 < κ)
    (h : Fits Z n (zoomed v.resPrime κ m f)) :
    (pack E I h).cap = (Fintype.card (Over.Ix E):ℝ) * (n * ∫ r, f r ∂logHaar) := by
  have hd := div_pos (pow_pos (one_pos.trans (prime_gt v.resPrime)) m) hκ
  rw [pack,multi_cap,capacity]
  unfold zoomed
  rw [logHaar_integral_mul hd]

theorem step_realizes (I : Sector) (hκ : 0 < κ) (hm : l+1 < m)
    (hx : X ≤ ceiling v.resPrime (l+1) m) (h : Dual v.resPrime (l+1) α β rate X)
    (ht : Steps v.resPrime X f) :
    Window 0 f ∧ ∃ hf : Fits Z (l+1) (zoomed v.resPrime κ m f),
      Realizes (action Z E (l+1) m) α β (pack E I hf) (rate * ∫ r, f r ∂logHaar) := by
  induction ht with
  | @tile b hb z hz hy =>
    have B : Frame Z (l+1) m b := ⟨hκ,hm,hb⟩
    have hv := Set.mem_Icc.mpr ⟨hy.1,hy.2.trans hx⟩
    refine ⟨level_window hb hy.1,fit B hv,?_⟩
    rw [area hb]
    exact constant_tile B I hz hv h hy.2
  | @join f k _ _ hd ih ik =>
    obtain ⟨wf,hf,h1⟩ := ih
    obtain ⟨wk,hk,h2⟩ := ik
    have hj : Fits Z (l+1) (zoomed v.resPrime κ m (f ⊔ k)) := join_fit hf hk
    have he : pack E I hj = pack E I hf ⊔ pack E I hk := by
      unfold pack
      rw [← join_multi,← join_master]
      rfl
    have hadd : (pack E I hf ⊔ pack E I hk).cap =
        (pack E I hf).cap + (pack E I hk).cap := by
      rw [← he,pack_cap E I hκ,pack_cap E I hκ,pack_cap E I hκ,integral_join wf wk hd]
      ring
    refine ⟨wf.sup wk,hj,?_⟩
    rw [he,integral_join wf wk hd,mul_add]
    exact merge _ _ _ (stable_multi Z E _ (stable_one Z I hf))
      (stable_multi Z E _ (stable_one Z I hk)) hadd h1 h2

end
end Erdos366.Cyclic
