import SK222Product
import SK222Edges
import SK221Threshold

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
theorem clearing222 {s ρ ε : ℝ} (hs : 0 < s) (hρ : 1 < ρ)
    (hmass : (∑ m ∈ Finset.range D.N, (order221 D m : ℝ) *
      ∑ p ∈ edges222 D s ρ m, Real.log p.val) ≤ s*ε) :
    ∃ c : E, c ≠ 0 ∧ (∀ v : FinPlace E, v.abv c ≤ 1) ∧
      (∀ v : InfinitePlace E, v c ≤ Real.exp (s*ε)) ∧
      ∀ (p : Nat.Primes) (v : PPlace E p.val) (m : ℕ),
        ShortRows.resonant D s ρ p m → ¬ShortRows.resonant D (ρ*s) ρ p m →
        v.val.abv c ≤ ((p.val:ℝ)^(order221 D m))⁻¹ := by
  let S := edges222 D s ρ
  let q := order221 D
  let N := edgeProduct222 D.N S q
  have hn : N ≠ 0 := (edgePos222 D.N S q).ne'
  refine ⟨(N:E),Nat.cast_ne_zero.mpr hn,fun v => ?_,fun v => ?_,fun p v m hm hn' => ?_⟩
  · exact v.isNonarchimedean.apply_natCast_le_one (map_zero_le v.abv 1) (map_one v.abv)
  · rw [InfinitePlace.map_natCast,edgeSize222 D.N S q]
    exact Real.exp_le_exp.mpr hmass
  exact divisorBound222 p v _ N
    (edgeFactor222 S q hm.1 (exitMem222 D hs hρ hm hn'))

theorem scaleMargin222 {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∀ s : ℝ, 0 < s →
      s*(ε/4) + (s*(ε/4) + s*(-(2:ℝ)/3-ε/2)) ≤
        Real.exp δ * s * (-(2:ℝ)/3+ε) := by
  obtain ⟨a,ha,h⟩ := margin221 (2/3) ε hε
  refine ⟨a,ha,fun δ hδ s hs => ?_⟩
  have hρ := Real.one_lt_exp_iff.mpr hδ.1
  linarith only [mul_lt_mul_of_pos_right (h δ hδ) hs,
    mul_lt_mul_of_pos_right hρ (mul_pos hs hε),mul_pos hs hε]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.clearing222
#print axioms Erdos366.Skeleton.Neutral.scaleMargin222
