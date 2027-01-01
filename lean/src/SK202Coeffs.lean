import SK202Flags
import OAI.NumberTheory.Transcendence.Arith.Place.Value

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
variable (b : Stage d) (p : Nat.Primes) (v : PPlace E p.val)

/-- Even when *all* weights of the block vanish, use the actual
flag reading. The inverse flag is integral at every finite place. -/
theorem coefs202 (h : Option S) (σ : Gal(E/ℚ)) {s ρ : ℝ}
    (χ : Idx n h → E) (hl : localRows d b.family d.mesh h σ s ρ p v χ)
    (hoff : ¬∃ m, ShortRows.resonant d.mesh s ρ p m) :
    ∃ a : Idx n h → E, (∀ l, χ l = ∑ i, a i * σ (blockFlag202 d b p v h i l : E)) ∧
      ∀ i, v.val.abv (a i) ≤ Real.exp
        (s * min (ShortRows.weight b.family n h p v i) (ρ * ShortRows.weight b.family n h p v i)) := by
  by_cases hw : ∃ i, ShortRows.weight b.family n h p v i ≠ 0
  · obtain ⟨a,ha,hb⟩ := hl.1 hw
    refine ⟨a,fun l => ?_,hb⟩
    simp only [castFlag202,ha l]
  have hz : ∀ i, ShortRows.weight b.family n h p v i = 0 := fun i =>
    Classical.byContradiction fun hh => hw ⟨i,hh⟩
  let a := fun i => ∑ j, χ j * (invBlock202 d b p v h j i : E)
  refine ⟨a,fun l => ?_,fun i => ?_⟩
  · unfold a
    simp only [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum,invSum202]
  have hh := hl.2.2 hz hoff
  simp only [hz,mul_zero,min_self,Real.exp_zero]
  have hi : Nonempty (Idx n h) := by
    cases h
    · exact ⟨(0 : Fin (n+1))⟩
    exact ⟨(0 : Fin 1)⟩
  refine (v.val.isNonarchimedean.apply_sum_le_sup Finset.univ_nonempty).trans ?_
  rw [Finset.sup'_le_iff]
  intro j _
  rw [map_mul]
  have hI := (FinPlace.isIntegral_iff _).mp (invBlock202 d b p v h j i).property v.val
  exact (mul_le_of_le_one_left (v.val.abv.nonneg _) (hh j)).trans hI

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.coefs202
