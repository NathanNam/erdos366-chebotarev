import SK223Local
import SK223Directions
import SK221Weight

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

def forms223 (x y : E) (T : Family E) (i : dirs223 x y T) : Row E →ₗ[E] E :=
  cross223 i.val.1 i.val.2

def choice223 (x y : E) (T : Family E) (v : FinPlace E) (z : Row E) (r : ℝ) : Prop :=
  Real.log (Gauge.sup v.place z) ≤ r ∨
    ∃ i, forms223 x y T i z ≠ 0 ∧ Real.log (v.abv (forms223 x y T i z)) ≤ r

omit [IsGalois ℚ E] in
theorem flagBound223 (hT : Wdata x y T) {s ρ : ℝ} (hs : 0 < s) (hr : 1 < ρ)
    (p : Nat.Primes) (v : PPlace E p.val) (hw : (T p v).w ≠ 0)
    (z : Row E) (hz : z ≠ 0) (h : (weighted221 T σ p v s ρ).Contains v.val z) :
    let w := (T p v).w * Real.log p.val
    Real.log (Gauge.sup v.val.place z) ≤ s/2*w ∧
      choice223 x y T v.val z ((-s/2)*w +
        s * (if z 0 * (T p v).f.j = z 1 * (T p v).f.i then w else 0)) := by
  let f := (T p v).f
  let w := (T p v).w * Real.log p.val
  have hn : 0 ≤ w := mul_nonneg (hT.1 p v).2.1 (Real.log_natCast_nonneg _)
  have hmin : min (w/2) (ρ*(w/2)) = w/2 :=
    min_eq_left (le_mul_of_one_le_left (by positivity) hr.le)
  have hmax : min (-w/2) (ρ*(-w/2)) ≤ -w/2 := min_le_left _ _
  have hs' := mul_le_mul_of_nonneg_left hmax hs.le
  let Q : Quad E := ⟨f.i,f.j,f.k,f.l⟩
  have he : flagPair199 T p v σ = Q := by simp [flagPair199,Q,f]
  unfold weighted221 at h
  dsimp only at h
  rw [he,hmin] at h
  have hint (a : ℤ) : v.val.abv (a:E) ≤ 1 :=
    v.val.isNonarchimedean.apply_intCast_le_one (map_zero_le v.val.abv 1)
      (map_one v.val.abv) v.val.abv.map_neg
  have hd : Q.det = 1 := f.det_cast
  have ht : s * min (-w/2) (ρ*(-w/2)) ≤ s * (w/2) :=
    hs'.trans (mul_le_mul_of_nonneg_left (by linarith) hs.le)
  obtain ⟨hm,hc⟩ := local223 v.val Q _ _ ht hd ⟨hint _,hint _,hint _,hint _⟩ z hz h
  refine ⟨by linarith only [hm],?_⟩
  split
  · left
    linarith only [hm]
  · rename_i hneq
    let i : dirs223 x y T := ⟨_,memFlag223 x y T p v hw⟩
    have hne : forms223 x y T i z ≠ 0 := sub_ne_zero.mpr hneq
    exact Or.inr ⟨i,hne,(hc hne).trans (by rw [mul_zero,add_zero];linarith only [hs'])⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.forms223
#print axioms Erdos366.Skeleton.Neutral.choice223
#print axioms Erdos366.Skeleton.Neutral.flagBound223
