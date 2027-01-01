import SK243End
import SK200Invariant

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Skeleton.ShortRows

omit [IsGalois ℚ E] in
/-- The scalar local condition bounds the pole in the original field.
On an active cell, the leading coefficient is one and the residual
term is integral in the specified completion. -/
theorem inverse248 (T : Family E) (D : Mesh) (i : S) (σ : Gal(E/ℚ))
    {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ) (v : FinPlace E)
    (χ : Idx n (some i) → E)
    (h : localRows d T D (some i) σ s ρ v.resPrime ⟨v,rfl⟩ χ) :
    v.abv (χ (0 : Fin 1)) ≤ (v.resPrime.val : ℝ) ^ (scalarQ183 d D i σ s ρ v) := by
  by_cases hr : ∃ m, resonant D s ρ v.resPrime m
  · obtain ⟨m,hm⟩ := hr
    let g := (frob v)⁻¹ * σ
    let u := (D.z m + D.z (m+1))/2
    let q := d.scalar i g u
    let A := algebraMap E v.place.Completion
    have hu : 0 < u := (bandPos183 D hm.1.le).trans (bandMid183 D hm.1).1
    rw [scalarOn183 d D i σ hs hρ v m hm]
    change v.abv (χ (0 : Fin 1)) ≤ (v.resPrime.val : ℝ) ^ q
    obtain ⟨z,hz,herr⟩ := h.2.1 m hm
    let z' : Fin 1 → v.place.Completion := z
    have h0 := herr (0 : Fin 1)
    change ‖A (χ (0 : Fin 1)) - ∑ l : Fin 1, (if q = 0 then 0 else
      z' l * A (σ (d.rows.finalRows g u (.inr i) (.inr i))) /
        (v.resPrime.val : v.place.Completion) ^ q)‖ ≤ 1 at h0
    rw [Fin.sum_univ_one] at h0
    by_cases hq : q = 0
    · rw [ite_eq_left hq, sub_zero, Place.norm_algebraMap] at h0
      rw [hq,pow_zero]
      exact h0
    · have h₁ := d.form.scalar g u hu i (Nat.pos_of_ne_zero hq)
      rw [ite_eq_right hq, h₁, map_one, map_one, mul_one] at h0
      let b := z' (0 : Fin 1) / (v.resPrime.val : v.place.Completion) ^ q
      have hN : ‖(v.resPrime.val : v.place.Completion)‖ = (v.resPrime.val : ℝ)⁻¹ := by
        rw [← map_natCast A, Place.norm_algebraMap]
        exact v.abv_resPrime
      have hp : 1 ≤ (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt.le
      have hpq := one_le_pow₀ hp (n := q)
      have hb : ‖b‖ ≤ (v.resPrime.val : ℝ) ^ q := by
        unfold b
        rw [norm_div, norm_pow, hN, inv_pow, div_inv_eq_mul]
        exact mul_le_of_le_one_left (zero_le_one.trans hpq) (hz (0 : Fin 1))
      have hadd := IsUltrametricDist.norm_add_le_max (A (χ (0 : Fin 1)) - b) b
      rw [sub_add_cancel, Place.norm_algebraMap] at hadd
      exact hadd.trans (max_le (h0.trans hpq) hb)
  · rw [scalarOff183 d D i σ s ρ v hr, pow_zero]
    exact h.2.2 (fun _ => by simp [ShortRows.weight]) hr (0 : Fin 1)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.inverse248
