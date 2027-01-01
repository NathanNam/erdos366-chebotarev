import F68SharpGrid

namespace Erdos366.Frob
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
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Jets Erdos366.Action Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n L l m j r : ℕ} {b : Set ℝ}
variable {X x : ℝ} {u : Tilt v.resPrime}

/-- The original higher frequency band at dilation D. -/
def liftedBand (D : ℝ) (b : Set ℝ) : Set ℝ := (fun z => D*z) '' b

theorem lifted_mem {D z : ℝ} (hD : 0 < D) :
    D*z ∈ liftedBand D b ↔ z ∈ b := by
  rw [liftedBand,mem_image]
  exact ⟨fun ⟨y,hy,h⟩ => mul_left_cancel₀ hD.ne' h ▸ hy, fun h => ⟨z,h,rfl⟩⟩

theorem lifted_band {D : ℝ} (hD : 0 < D) (hb : IsBand b) :
    IsBand (liftedBand D b) := by
  have ht : liftedBand D b = (fun z => D⁻¹*z) ⁻¹' b := by
    ext z
    rw [mem_preimage,← lifted_mem (b := b) hD,mul_inv_cancel_left₀ hD.ne']
  rw [ht]
  exact hb.dilate (inv_pos.mpr hD)

theorem lifted_simple {q D : ℝ} (hD : 0 < D) (hi : SimpleBand q b) :
    SimpleBand q (liftedBand D b) := by
  unfold SimpleBand at *
  filter_upwards [scaled_ae (inv_pos.mpr hD) hi] with z hz
  have aux (i : ℤ) (h : q^i*z ∈ liftedBand D b) : q^i*(D⁻¹*z) ∈ b := by
    rw [← lifted_mem hD,mul_left_comm (q^i),mul_inv_cancel_left₀ hD.ne']
    exact h
  exact fun i j hi hj => hz i j (aux i hi) (aux j hj)

theorem lifted_mass {D : ℝ} (hD : 0 < D) : logHaar (liftedBand D b) = logHaar b :=
  logHaar_image_mul hD _

theorem lifted_profile {D : ℝ} (hD : 0 < D) (b : Set ℝ) (x : ℝ) :
    (fun z => level (liftedBand D b) (D*x) (D*z)) = level b x := by
  funext z
  by_cases h : z ∈ b
  · rw [level,level,indicator_of_mem ((lifted_mem hD).mpr h),indicator_of_mem h,
      mul_div_mul_left _ _ hD.ne']
  · rw [level,level,indicator_of_notMem ((lifted_mem hD).not.mpr h),indicator_of_notMem h]

theorem constant_admissible (hb : IsBand b) (hx : 0 ≤ x) (hx' : x ≤ X) :
    Admissible b X (level b x) := by
  refine ⟨level_window hb hx,Eventually.of_forall fun _ h => indicator_of_notMem h _,
    Eventually.of_forall fun z hz => ?_⟩
  exact (level_energy b hx z (hb.pos hz)).trans hx'

theorem level_exact (hb : IsBand b) (x : ℝ) :
    ∀ z ∈ b, z * level b x z = x := by
  intro z hz
  rw [level,indicator_of_mem hz,mul_div_cancel₀ _ (hb.pos hz).ne']

end
end Erdos366.Frob
