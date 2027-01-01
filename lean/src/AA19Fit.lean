import AA19Height

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
variable {p : Nat.Primes} {β γ : Type}
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
attribute [local instance] Erdos366.Columns.library_profiles
variable [Fintype β] [Fintype γ]

theorem base_band (p : Nat.Primes) : IsBand (base p) :=
  ⟨measurableSet_Ico,⟨1,one_pos,fun _ h => h.1⟩,⟨p.val,fun _ h => h.2.le⟩⟩

def support (A : Family p β) : Set ℝ :=
  base p ∪ ⋃ j ∈ (Finset.univ : Finset β), A.active j

theorem support_band (A : Family p β) : IsBand (support A) :=
  (base_band p).union (band_total A.active A.band Finset.univ)

theorem support_bound (A : Family p β) :
    ∃ R : ℝ, (p.val:ℝ) ≤ R ∧ support A ⊆ Iic R := by
  obtain ⟨b,hb⟩ := (support_band A).upper
  exact ⟨max p.val b,le_max_left ..,hb.trans (Iic_subset_Iic.mpr (le_max_right ..))⟩

theorem active_sub (A : Family p β) (j : β) : A.active j ⊆ support A :=
  fun _ h => Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_univ _,h⟩)

variable {s S : Set ℝ} {H w R ε : ℝ} {f : ℝ → ℝ}

theorem depth_window (hs : IsBand s) (hw : 0 ≤ w) :
    Window 0 (depth s w) := by
  refine hs.window (measurable_const.indicator hs.measurable)
    (fun _ _ h => indicator_of_notMem h _) ?_ w ?_
  · intro u hu
    rwa [depth,indicator_of_mem hu]
  · intro u hu
    rw [depth,indicator_of_mem hu]

theorem Near.level_bound (h : Near s w ε f) (hs : s ⊆ S) (hR : S ⊆ Iic R)
    (hε : 0 ≤ ε) (hr : 0 ≤ R) (u : ℝ) (hu : 0 < u) :
    f u ≤ depth s w u ∧ depth s w u ≤ f u + Columns.level S (R*ε) u := by
  refine ⟨h.below u hu,?_⟩
  by_cases he : u ∈ s
  · rw [depth,indicator_of_mem he,Columns.level,indicator_of_mem (hs he)]
    apply (h.near u he).trans
    apply add_le_add_right
    rw [le_div_iff₀ hu,mul_comm]
    exact mul_le_mul_of_nonneg_right (hR (hs he)) hε
  · rw [depth,indicator_of_notMem he]
    apply add_nonneg (h.win.le hu)
    by_cases hx : u ∈ S
    · rw [Columns.level,indicator_of_mem hx]
      exact div_nonneg (mul_nonneg hr hε) hu.le
    · rw [Columns.level,indicator_of_notMem hx]

theorem Near.fitted {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) {l d : ℕ} (h : Near s w ε f)
    (hs : IsBand s) (hb : s ⊆ Iic R) (hw : 0 ≤ w) (hwH : w ≤ H) (hr : 0 ≤ R)
    (hκ : 0 < κ) (hd : l+1 < d) (he : R*H ≤ ceiling v.resPrime (l+1) d) :
    Fits Z (l+1) (zoomed v.resPrime κ d (depth s w)) ∧
    Fits Z (l+1) (zoomed v.resPrime κ d f) := by
  have hX := mul_nonneg hr (hw.trans hwH)
  have hk (u : ℝ) (hu : 0 < u) : u * depth s w u ≤ R*H := by
    by_cases ht : u ∈ s
    · rw [depth,indicator_of_mem ht]
      exact mul_le_mul (hb ht) hwH hw hr
    · rw [depth,indicator_of_notMem ht,mul_zero]
      exact hX
  exact ⟨fits_energy Z hκ hd ⟨hX,he⟩ (depth_window hs hw) hk,
    fits_energy Z hκ hd ⟨hX,he⟩ h.win fun u hu =>
      (mul_le_mul_of_nonneg_left (h.below u hu) hu.le).trans (hk u hu)⟩

end
end Erdos366.Cells
