import Z19Rejoin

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

theorem union_band {α : Type} (A : α → Set ℝ) (hA : ∀ i, IsBand (A i)) (D : Finset α) :
    IsBand (⋃ i ∈ D, A i) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [IsBand.empty]
  | insert i D _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hA i).union ih

theorem valid_family {α : Type} (q : Nat.Primes) (A : α → Set ℝ) (r : α → ℤ)
    (x : α → ℝ) (D : Finset α) {L : ℕ}
    (hA : ∀ i, IsBand (A i)) (hx : ∀ i, 0 ≤ x i)
    (hX : ∀ i, (q.val:ℝ)^(r i) * x i ≤ (n:ℝ) * Real.log q.val)
    (hk : (n:ℝ) ≤ (q.val:ℝ)^(k-L)) :
    ∃ b, IsBand b ∧ ∀ i ∈ D, Admissible b (Rho.top q n L k)
      (shifted q (r i) (A i) (x i)) := by
  have hp : 0 < (q.val:ℝ) := by exact_mod_cast q.property.pos
  let C := fun i => (fun u => (q.val:ℝ)^(r i) * u) '' A i
  have hC : ∀ i, IsBand (C i) := fun i => band_image (hA i) (zpow_pos hp _)
  have hb := union_band C hC D
  refine ⟨_,hb,fun i hi => ?_⟩
  have h₀ := mul_nonneg (zpow_pos hp (r i)).le (hx i)
  refine ⟨level_window (hC i) h₀, Eventually.of_forall fun z hz => ?_,
    Eventually.of_forall fun z hz => ?_⟩
  · exact indicator_of_notMem (show z ∉ C i from fun h => hz (mem_iUnion₂.mpr ⟨i,hi,h⟩)) _
  · rw [common_top q hk]
    exact (level_energy (C i) h₀ z (hb.pos hz)).trans (hX i)

end
end Erdos366.Aligned
