import SK187Mix
import Mathlib.Analysis.Convex.Function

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

open WindowPrice
variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

variable {C : Type} [Fintype C]
  (r : Readings E C G) (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)

/-- Cost at one prefix and a common offset of the identity taps.
There is no copy of the starting ground in this cost. In particular
negative offsets really lower the starting depths when forming f. -/
def shiftCost187 (t : ℝ) : ℝ :=
  sys.C.cost (r.background + r.markers + prefixes r pr l +
    extension r (1 : Matrix C C (𝓞 E)) (fun _ => t)) /
      ((r.A:ℝ) * batch G * r.out.mass)

def shiftSlope187 (mZ : ℕ) (D₀ : ℝ) : ℝ :=
  (Fintype.card C : ℝ) * fee r pr l - (mZ:ℝ) * Module.finrank ℚ E * D₀

theorem shiftGround187 :
    shiftCost187 r sys pr l 0 = sys.C.cost (base r pr l) /
      ((r.A:ℝ) * batch G * r.out.mass) := by
  have hid (i : C) : (1 : Matrix C C (𝓞 E)) i =
      (fun j => if i = j then 1 else 0) := by
    funext j
    exact Matrix.one_apply
  simp only [shiftCost187,extension,hid,add_zero,base,ground]

/-- The same finite literal taps and normalization are used at both
offsets, so convexity follows directly from the transfer of Mix. -/
theorem shiftMix187 (u v s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    shiftCost187 r sys pr l ((1-s)*u + s*v) ≤
      (1-s)*shiftCost187 r sys pr l u + s*shiftCost187 r sys pr l v := by
  have hc := sys.C_transfer.mix hs
    ((Test.Mix.refl (r.background + r.markers + prefixes r pr l) s).add
      (extensionMix187 r (1 : Matrix C C (𝓞 E)) (fun _ => u) (fun _ => v) s))
  have hn : 0 < (r.A:ℝ) * batch G * r.out.mass :=
    mul_pos (mul_pos (Nat.cast_pos.mpr r.many) (batch_pos G)) r.out.mass_pos
  simp only [shiftCost187,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hc hn.le

theorem shiftConvex187 :
    ConvexOn ℝ Set.univ (shiftCost187 r sys pr l) := by
  refine ⟨convex_univ,?_⟩
  intro u _ v _ a b ha hb hab
  have he : a = 1-b := eq_sub_of_add_eq hab
  simp only [smul_eq_mul,he]
  exact shiftMix187 r sys pr l u v b ⟨hb,by linarith only [ha,hab]⟩

/-- Extrapolation to z gives an upper bound on the cost of moving
from u to v. If v already lies beyond z the raw endpoint bounds suffice. -/
theorem shiftInterp187 (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f)
    {A u v z s : ℝ} (hu : |f u| ≤ A) (hv : |f v| ≤ A) (hz : |f z| ≤ A)
    (hs : 0 ≤ s) (he : v = (1-s)*u + s*z) :
    f v - f u ≤ s*(2*A) := by
  by_cases h : s ≤ 1
  · have hc := hf.2 (Set.mem_univ u) (Set.mem_univ z)
      (sub_nonneg.mpr h) hs (sub_add_cancel _ _)
    simp only [smul_eq_mul,← he] at hc
    have hu' := (abs_le.mp hu).1
    have hz' := (abs_le.mp hz).2
    have hdiff : f z - f u ≤ 2*A := by linarith only [hu',hz']
    linarith only [hc,mul_le_mul_of_nonneg_left hdiff hs]
  · have hdiff : f v - f u ≤ 2*A := by
      linarith only [(abs_le.mp hu).1,(abs_le.mp hv).2]
    exact hdiff.trans (le_mul_of_one_le_left
      (mul_nonneg zero_le_two ((abs_nonneg _).trans hu)) (lt_of_not_ge h).le)

/-- Local secant estimate on a half-size interval. The same s=4θ/D
works in both orientations, including θ=0. -/
theorem shiftSecant187 (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f)
    {D A c k t θ : ℝ} (hD : 0 < D)
    (henv : ∀ u : ℝ, |u| ≤ D/2 → |f u - (c + u*k)| ≤ A)
    (ht : |t| ≤ D/4) (htθ : |t+θ| ≤ D/4) (hθ : 0 ≤ θ) :
    |f (t+θ) - f t - θ*k| ≤ 8*θ*A/D := by
  let g : ℝ → ℝ := fun u => f u - (c + u*k)
  have hg : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ,?_⟩
    intro u hu v hv a b ha hb hab
    have hm := hf.2 hu hv ha hb hab
    simp only [g,smul_eq_mul] at hm ⊢
    linarith only [hm,congrArg (fun x : ℝ => x*c) hab]
  have ht' : |g t| ≤ A := henv _ (ht.trans (by linarith only [hD]))
  have htθ' : |g (t+θ)| ≤ A := henv _ (htθ.trans (by linarith only [hD]))
  have hright : |g (t+D/4)| ≤ A := by
    apply henv
    have h := abs_le.mp ht
    rw [abs_le]
    constructor <;> linarith only [h.1,h.2,hD]
  have hleft : |g (t+θ-D/4)| ≤ A := by
    apply henv
    have h := abs_le.mp htθ
    rw [abs_le]
    constructor <;> linarith only [h.1,h.2,hD]
  have hs : 0 ≤ 4*θ/D := by positivity
  have he : f (t+θ) - f t - θ*k = g (t+θ) - g t := by unfold g; ring
  rw [he,show 8*θ*A/D = 4*θ/D*(2*A) by ring,abs_le]
  constructor
  · rw [neg_le,neg_sub]
    exact shiftInterp187 g hg htθ' ht' hleft hs (by field_simp; ring)
  · exact shiftInterp187 g hg ht' htθ' hright hs (by field_simp; ring)

/-- Spectral 10977–10985, 11015–11023 on the actual one-prefix
identity readings. The discrepancy envelope includes all fixed
subtractions and normalizations in its intercept and error. -/
theorem shift187 (mZ : ℕ) (D₀ : ℝ) (hG : 0 < G) {A c t θ : ℝ}
    (henv : ∀ u : ℝ, |u| ≤ (G:ℝ)^6/2 →
      |shiftCost187 r sys pr l u - (c + u * shiftSlope187 r pr l mZ D₀)| ≤ A)
    (ht : |t| ≤ (G:ℝ)^6/4) (htθ : |t+θ| ≤ (G:ℝ)^6/4) (hθ : 0 ≤ θ) :
    |shiftCost187 r sys pr l (t+θ) - shiftCost187 r sys pr l t -
      θ * shiftSlope187 r pr l mZ D₀| ≤ 8*θ*A/(G:ℝ)^6 :=
  shiftSecant187 _ (shiftConvex187 r sys pr l) (by positivity) henv ht htθ hθ

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shiftCost187
#print axioms Erdos366.Skeleton.Neutral.shiftSlope187
#print axioms Erdos366.Skeleton.Neutral.shiftGround187
#print axioms Erdos366.Skeleton.Neutral.shiftMix187
#print axioms Erdos366.Skeleton.Neutral.shiftConvex187
#print axioms Erdos366.Skeleton.Neutral.shiftInterp187
#print axioms Erdos366.Skeleton.Neutral.shiftSecant187
#print axioms Erdos366.Skeleton.Neutral.shift187
