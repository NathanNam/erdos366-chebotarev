import Z19Ceiling

namespace Erdos366.Aligned
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Diagonal Erdos366.Sep
open Erdos366.Rho Erdos366.Bands MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {Z : ScaledModel v κ} {s : Set ℝ} {l d m k n J : ℕ}
    (B : Frame Z (l+1) d s) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
local notation "p" => v.resPrime.val

/-- A single root k on the original side. The auxiliary d+r can differ
for every occurrence. Only the original energy is bounded by n log p. -/
theorem shifted_step (e : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    (a : ℝ) (r : ℤ) (j : ℕ) {X : ℝ} (he : X ∈ Icc 0 (ceiling v.resPrime (l+1) d))
    (hJ : 1 ≤ J) (hn : 1 ≤ n) (hl : J+n-1 ≤ l+1)
    (hk : l+1 < k) (hk' : (n:ℝ) ≤ (p:ℝ)^(k-(l+1)))
    (hj : j ≤ J) (hd : (l:ℤ)+1 < (d:ℤ)+r)
    (hX : (p:ℝ)^r * X ≤ (n:ℝ)*Real.log p) :
    arithmetic Z I e σ a j (l+1) k (shifted v.resPrime r s X) =
      ((jetProbe B I r (branchOf (v := v) e σ) j he).raw.shift (up a)).pull (up a)
        (overLit Z E (l+1)) := by
  let D := ((d:ℤ)+r).toNat
  have hD : (D:ℤ) = (d:ℤ)+r := by unfold D; omega
  have hm : l+1 < D := by omega
  have hp : 0 < (p:ℝ) := by exact_mod_cast v.resPrime.property.pos
  have hpos := zpow_pos hp r
  let A := (fun t => (p:ℝ)^r*t) '' s
  have hb : IsBand A := band_image B.band hpos
  have h0 := mul_nonneg hpos.le he.1
  have ha (u : ℝ) (hu : u ∈ A) : u * shifted v.resPrime r s X u ≤ (p:ℝ)^r * X :=
    level_energy A h0 u (hb.pos hu)
  have h₁ : (p:ℝ)^r * X ≤ Rho.top v.resPrime n (l+1) k := by
    rw [common_top v.resPrime hk']
    exact hX
  have h₂ := bound_step v.resPrime r B.more hm hD he.2 hX
  rw [shifted,alignment Z I e σ a r hD B.pos hJ hn hj hl hk hm hb (level_window hb h0)
    (Eventually.of_forall fun _ hu => indicator_of_notMem hu _)
    (Eventually.of_forall fun u hu => (ha u hu).trans h₁)
    (Eventually.of_forall fun u hu => (ha u hu).trans h₂),
    cancel_step s X hpos]
  exact aligned_jet B I r _ j he _

end
end Erdos366.Aligned
