import Y69Law
import Y69Single
import Y69Alg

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

def Dual (q : Nat.Primes) {E : Type} [Field E] [NumberField E] (L : ℕ)
    (a b : (prism q).R E) (rate X : ℝ) : Prop :=
  ∀ z : Tilt q, z ≠ 0 → nu q z ≤ X →
    b * a ∈ floorIdeal E z L ∧ ScalarSeries z L a (rate * nu q z) ∧
    ScalarSeries z L b (((Fintype.card (Over.Ix E):ℝ)*L - rate)*nu q z)

theorem width_nn (hb : IsBand b) : 0 ≤ width b :=
  setIntegral_nonneg hb.measurable (fun _ h => inv_nonneg.mpr (hb.pos h).le)

theorem constant_tile (I : Sector) (hu : u ≠ 0)
    (hx : nu v.resPrime u ∈ Icc 0 (ceiling v.resPrime (l+1) m))
    (h : Dual v.resPrime (l+1) α β rate X) (hy : nu v.resPrime u ≤ X) :
    Realizes (action Z E (l+1) m) α β (multi Z E (block B I hx))
      (rate * (nu v.resPrime u * width b)) := by
  rcases (width_nn B.band).eq_or_lt with hb|hb
  · have he : multi Z E (block B I hx) = ⊥ := by
      rw [← BProbe.cap_eq_zero,multi_cap,block_cap,← hb]
      simp
    unfold Realizes
    rw [he,← hb,Coeff.star_bot,le_bot_iff.mp ((action Z E (l+1) m).ker_le α (⊥ :
      BProbe Z.series I (fun i => Over E (T Z (l+1) i))))]
    simp
  obtain ⟨hk,ha,hb'⟩ := h u hu hy
  refine two_costs _ _ _ _ _ _
    (stable_multi Z E _ (stable_one Z I _)) ?_ ((multi_cap Z E _).trans
      (congrArg ((Fintype.card (Over.Ix E):ℝ) * ·) (block_cap B I hx))) ?_ ?_
  · rw [tensor_ann B E I hb hx hu]
    exact hk
  · exact (scalar_bound B I hb hx hu ha).trans_eq (mul_assoc ..)
  · exact (scalar_bound B I hb hx hu hb').trans_eq (by ring)

end
end Erdos366.Cyclic
