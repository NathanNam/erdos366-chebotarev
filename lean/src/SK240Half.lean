import SK240Conjugate
import SK240Pair
import SK183BandAway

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

/-- At late bands, an entire matched place and its translate can spend
at most the original place's allowance. The finite exceptional places
are excluded by the band geometry. -/
theorem half240 (hy : y ≠ 0) {g r : Gal(E/ℚ)} (hr : r (x/y) = x/y)
    (hm : r (g (x/y)) ≠ g (x/y)) {ρ : ℝ} (hρ : 1 < ρ) :
    ∀ᶠ j : ℕ in atTop, 2 * matching223 x y (g x) (g y) D (ρ^j) ρ ≤
      ∑ m ∈ Finset.range D.N, (order221 D m : ℝ) *
        ∑ p ∈ cellPrimes183 D (ρ^j) ρ m, Real.log p.val := by
  let bad := {v : FinPlace E | ¬ frob (r • v) = r * frob v * r⁻¹}
  have fin : bad.Finite := conjugate240 r
  let Q := fin.toFinset.image FinPlace.resPrime
  filter_upwards [bandAvoid183 D Q hρ] with j late
  let w := part223 x y (g x) (g y) D (ρ^j) ρ
  let t := total223 (E := E) D (ρ^j) ρ
  have h := partMean223 x y (g x) (g y) D (ρ^j) ρ
  rw [two_mul]
  refine (h.add (rotated240 r h)).le
    (constMean200 E D (order221 D) (pow_pos (zero_lt_one.trans hρ) j) hρ) ?_
  intro v
  change w v + w (r • v) ≤ t v
  rcases v with v | v
  · rw [Place.smul_inf]
    exact (zero_add (0:ℝ)).le
  rw [Place.smul_fin]
  have eq : t (.fin (r • v)) = t (.fin v) := by
    simp only [t,total223,scalarCost183,FinPlace.resPrime_smul]
  have hp : 0 ≤ t (.fin v) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  by_cases good : frob (r • v) = r * frob v * r⁻¹
  · have hn := disjoint240 hy hr hm v good
    change (if g x * frob v y = g y * frob v x then t (.fin v) else 0) +
      (if g x * frob (r • v) y = g y * frob (r • v) x then t (.fin (r • v)) else 0) ≤ _
    rw [eq]
    split <;> split
    · exact False.elim (hn ⟨by assumption,by assumption⟩)
    · exact (add_zero _).le
    · exact (zero_add _).le
    simpa only [zero_add] using hp
  · have mem : v.resPrime ∈ Q := Finset.mem_image.mpr
      ⟨v,fin.mem_toFinset.mpr good,rfl⟩
    have ht : t (.fin v) = 0 := by
      simp only [t,total223,scalarCost183,constQ200,dite_eq_right (late _ mem),Nat.cast_zero,zero_mul]
    simp only [w,part223,show total223 (E := E) D (ρ^j) ρ (.fin (r • v)) = 0 from eq.trans ht,
      show total223 (E := E) D (ρ^j) ρ (.fin v) = 0 from ht,ht,ite_self,add_zero,le_refl]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.half240
