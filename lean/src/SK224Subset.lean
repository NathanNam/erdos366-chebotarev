import SK183BandSum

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


open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (i : S) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
theorem subset224 (Q : Finset Nat.Primes) {s ρ : ℝ} (hs : 0 < s) :
    ∑ p ∈ Q, ∑ v : PPlace E p.val, v.place.weight *
      ((scalarQ183 d D i σ s ρ v.val : ℝ) * Real.log p.val) / s ≤
    poleSum183 d D i σ s ρ / s := by
  unfold poleSum183
  rw [Finset.sum_div]
  let F := fun p : Nat.Primes => ∑ v : PPlace E p.val,
    v.place.weight * ((scalarQ183 d D i σ s ρ v.val : ℝ) * Real.log p.val) / s
  let R := (finiteResonant183 D s ρ).toFinset
  calc
    _ = ∑ p ∈ Q ∩ R, F p := by
      symm
      refine Finset.sum_subset (Finset.inter_subset_left) fun p hp hn => ?_
      have he : ¬ ∃ m, resonant D s ρ p m := fun h =>
        hn (Finset.mem_inter.mpr ⟨hp,(Set.Finite.mem_toFinset _).mpr h⟩)
      refine Finset.sum_eq_zero fun v _ => ?_
      have hv : v.val.resPrime = p := Subtype.ext v.property
      rw [scalarOff183 d D i σ s ρ v.val (by rw [hv]; exact he)]
      simp
    _ ≤ ∑ p ∈ R, F p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun p _ _ => Finset.sum_nonneg fun v _ =>
          div_nonneg (mul_nonneg v.place.weight_pos.le
            (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))) hs.le)
    _ = _ := Finset.sum_congr rfl fun p _ => (Finset.sum_div _ _ _).symm

omit [IsGalois ℚ E] in
theorem poleNonneg224 (s ρ : ℝ) : 0 ≤ poleSum183 d D i σ s ρ :=
  Finset.sum_nonneg fun _p _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg v.place.weight_pos.le (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.subset224
#print axioms Erdos366.Skeleton.Neutral.poleNonneg224
