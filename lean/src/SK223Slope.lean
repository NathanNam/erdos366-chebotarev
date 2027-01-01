import SK223Match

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


open OAI.NumberTheory.Beal.NeutralSubstitution Global366.SymStep
open Erdos366.Skeleton.ShortRows Erdos366.DMap Global366.GainLink.Packet
open OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
theorem proportional223 (hx : Nonrational x y) {u w : E} (hn : u ≠ 0 ∨ w ≠ 0)
    (g : Gal(E/ℚ)) (hg : u * g y = w * g x) :
    w ≠ 0 ∧ u/w ∈ orbitSet x y ∧ ∀ a b : E, u*b = w*a ↔ g x * b = g y * a := by
  have hy : g y ≠ 0 := (map_ne_zero_iff g g.injective).mpr hx.1
  have hw : w ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hg
    exact (hn.resolve_right (not_not.mpr hz)) ((mul_eq_zero.mp hg).resolve_right hy)
  refine ⟨hw,orbit_mem_iff.mpr ⟨g,?_⟩,?_⟩
  · rw [map_div₀, eq_comm, div_eq_div_iff hw hy, hg, mul_comm]
  intro a b
  calc
    u*b = w*a ↔ g y * (u*b) = g y * (w*a) := (mul_right_inj' hy).symm
    _ ↔ w * (g x*b) = w * (g y*a) := by
      rw [show g y*(u*b) = w*(g x*b) by linear_combination b*hg,
        show g y*(w*a) = w*(g y*a) by ring]
    _ ↔ _ := mul_right_inj' hw

omit [IsGalois ℚ E] in
theorem matchTransfer223 (hx : Nonrational x y) {u w : E} (hn : u ≠ 0 ∨ w ≠ 0)
    (g : Gal(E/ℚ)) (hg : u * g y = w * g x) (D : Mesh) (s ρ : ℝ) :
    matching223 x y u w D s ρ = matching223 x y (g x) (g y) D s ρ := by
  apply congrArg mean
  funext v
  rcases v with v | v
  · rfl
  exact if_congr ((proportional223 hx hn g hg).2.2 _ _) rfl rfl

theorem slope223 (hx : Nonrational x y) (hst : Global366.GainLink.SlotStable x y T)
    {s ρ ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (u w : E) (hn : u ≠ 0 ∨ w ≠ 0)
    (hmatch : ∀ g : Gal(E/ℚ), u * g y = w * g x →
      matching223 x y (g x) (g y) D s ρ ≤ s*(2/3 + flagMass T/2 + ε/8)) :
    -s/2 * flagMass T + s*lineFlagMass u w T + matching223 x y u w D s ρ ≤
      s*(2/3 + ε/8) := by
  by_cases h : ∃ g : Gal(E/ℚ), u * g y = w * g x
  · obtain ⟨g,hg⟩ := h
    obtain ⟨hw,ho,_⟩ := proportional223 hx hn g hg
    have hzero : lineFlagMass u w T = 0 := by
      simp [lineFlagMass,lineFlagAt,orbit_no_flag hx hw ho]
    rw [hzero,matchTransfer223 hx hn g hg]
    linarith only [hmatch g hg]
  have hh := (Global366.GainLink.slotStable_iff hx).mp hst u w hn
  have hn' : 0 ≤ lineMarkMass x y u w := by
    unfold lineMarkMass
    split
    · unfold Profile366.mass
      positivity
    exact le_rfl
  unfold Profile366.mass at hh
  linarith only [noMatch223 x y u w D s ρ h,mul_le_mul_of_nonneg_left
    (show lineFlagMass u w T ≤ (flagMass T + 4/3)/2 by linarith only [hh,hn']) hs.le,mul_pos hs hε]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.proportional223
#print axioms Erdos366.Skeleton.Neutral.matchTransfer223
#print axioms Erdos366.Skeleton.Neutral.slope223
