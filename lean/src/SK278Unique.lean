import SK240End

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

omit [IsGalois ℚ E] in
/-- Distinct conjugate points have disjoint matching charges at every
place, so two charges cannot both exceed half the eventual total. -/
theorem unique278 (D : Mesh) (hn : 0 < n) (he : Even n) (hy : y ≠ 0)
    (hD : partition d D) {ρ μ : ℝ} (hr : 1 < ρ) (hm : 0 < μ) :
    ∀ᶠ j : ℕ in atTop, ∀ g h : Gal(E/ℚ),
      ρ^j*(2/3+μ) < matching223 x y (g x) (g y) D (ρ^j) ρ →
      ρ^j*(2/3+μ) < matching223 x y (h x) (h y) D (ρ^j) ρ →
      g (x/y) = h (x/y) := by
  filter_upwards [upper223 d D hn he hD hr (show 0 < 2*μ by positivity)] with j hj
  intro g h hg hh
  by_contra hne
  have hab := (partMean223 x y (g x) (g y) D (ρ^j) ρ).add
    (partMean223 x y (h x) (h y) D (ρ^j) ρ)
  have htotal := constMean200 E D (order221 D) (pow_pos (zero_lt_one.trans hr) j) hr
  suffices hle : matching223 x y (g x) (g y) D (ρ^j) ρ +
      matching223 x y (h x) (h y) D (ρ^j) ρ ≤
      ∑ m ∈ Finset.range D.N, (order221 D m : ℝ) *
        ∑ p ∈ cellPrimes183 D (ρ^j) ρ m, Real.log p.val by
    linarith only [hj, hg, hh, hle]
  refine hab.le htotal ?_
  rintro (v|v)
  · exact (zero_add (0:ℝ)).le
  let t := total223 (E := E) D (ρ^j) ρ (.fin v)
  have hp : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have eq (s : Gal(E/ℚ)) (hs : s x * frob v y = s y * frob v x) :
      s (x/y) = frob v (x/y) := by
    rw [map_div₀,map_div₀,div_eq_div_iff (map_ne_zero_iff _ s.injective |>.mpr hy)
      (map_ne_zero_iff _ (frob v).injective |>.mpr hy),hs,mul_comm]
  change (if g x * frob v y = g y * frob v x then t else 0) +
    (if h x * frob v y = h y * frob v x then t else 0) ≤ t
  split <;> split
  · exact False.elim (hne ((eq g (by assumption)).trans (eq h (by assumption)).symm))
  · exact (add_zero _).le
  · exact (zero_add _).le
  simpa only [zero_add] using hp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.unique278
