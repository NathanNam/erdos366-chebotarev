import SK175Selected
import OAI.NumberTheory.Beal.SectorTap.SweepPrice
import Mathlib.NumberTheory.NumberField.House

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


open scoped BigOperators

omit [IsGalois ℚ E]

/-- Center a coordinate at an arbitrary predictor using prior information.
The predictor can already include a fixed centering term. -/
def residue213 {X R : Type} (x : X → 𝓞 E) (P : ℕ) (r : X → R)
    (est : (E →+* ℂ) → R → ℂ) (σ : E →+* ℂ) (t : X) : ℂ :=
  σ (x t) / (P : ℂ) - est σ (r t)

/-- The lattice separation argument of Beal/SectorTap/SweepRecover, here
applied to the integer difference in a known prefix coset. -/
theorem lattice213 (w : 𝓞 E) (h : ∀ σ : E →+* ℂ, |(σ w).re + (σ w).im| < 1) :
    w = 0 := by
  by_contra hn
  obtain ⟨σ,hσ⟩ := exists_conjugate_one_le_norm hn
  have hp := abs_lt.mp (h σ)
  have hm := abs_lt.mp (h ((starRingEnd ℂ).comp σ))
  simp only [RingHom.comp_apply, Complex.conj_re, Complex.conj_im] at hm
  refine (hσ.trans (Complex.norm_le_abs_re_add_abs_im _)).not_gt ?_
  rw [abs_eq_max_neg, abs_eq_max_neg, max_add, add_max, add_max, max_lt_iff, max_lt_iff,
    max_lt_iff]
  exact ⟨⟨hp.2,hm.2⟩,⟨by linarith, by linarith⟩⟩

/-- Floor codes for the scaled residual are injective within any fibre
of the advice, even when no predictor takes values in the field. -/
theorem decode213 {X R : Type} (x : X → 𝓞 E) {P : ℕ} (hP : P ≠ 0)
    (r : X → R) (est : (E →+* ℂ) → R → ℂ)
    (hp : ∀ t t', r t = r t' → (P : 𝓞 E) ∣ x t - x t') {t t' : X} (hr : r t = r t')
    (hc : ∀ σ, ⌊(residue213 x P r est σ t).re + (residue213 x P r est σ t).im⌋ =
                ⌊(residue213 x P r est σ t').re + (residue213 x P r est σ t').im⌋) :
    x t = x t' := by
  obtain ⟨w,hw⟩ := hp t t' hr
  have hw₀ : w = 0 := by
    refine lattice213 w fun σ => ?_
    have h : (x t : E) - (x t' : E) = P * (w : E) := by exact_mod_cast hw
    have he : residue213 x P r est σ t - residue213 x P r est σ t' = σ w := by
      rw [residue213,residue213,hr, sub_sub_sub_cancel_right, ← sub_div, ← map_sub, h,
        map_mul, map_natCast, mul_div_cancel_left₀ _ (by exact_mod_cast hP)]
    rw [← he, Complex.sub_re, Complex.sub_im, sub_add_sub_comm]
    exact Int.abs_sub_lt_one_of_floor_eq_floor (hc σ)
  rw [hw₀,mul_zero] at hw
  exact sub_eq_zero.mp hw

/-- A sweep for one literal coordinate using earlier taps and the prefix.
Adjoining arbitrary other readings is permitted by `Read.Bound`.
Summing the per-embedding floor estimates avoids an entropy comparison. -/
theorem floor213 {ι X R : Type} {u : Ultrafilter ι} [Fintype X] [Nonempty X]
    (L : Series u) {A : Env X} {J : Sector} {a b : ℝ}
    (x : X → 𝓞 E) {P : ℕ} (hP : P ≠ 0) (r : X → R)
    (est : (E →+* ℂ) → R → ℂ)
    (hp : ∀ t t', r t = r t' → (P : 𝓞 E) ∣ x t - x t')
    (s : (E →+* ℂ) → ℝ) (hab : a ≤ b) (hs : ∀ σ, 0 ≤ s σ)
    (ht : ∀ σ, A.Typed J (residue213 x P r est σ))
    (hm : ∀ σ, (𝔼 t, ‖residue213 x P r est σ t‖ ^ 2) ≤ Real.exp (s σ) ^ 2) :
    (Read.tap (up b) (fun _ => x) : Read L (fun _ => A)).Bound
      (Read.tap (up a) (fun _ => x) ⊔ Read.tap (up b) (fun _ => r))
      (Asymptotic.const u (J.mass * (b-a) * ∑ σ, (s σ + 7))) := by
  let z := residue213 x P r est
  let m (σ : E →+* ℂ) (t : X) := ⌊(z σ t).re + (z σ t).im⌋
  let f (d : ℝ) (σ : E →+* ℂ) : Read L (fun _ => A) :=
    Read.tap (up d) (fun _ => m σ)
  have hb : (Finset.univ.sup (f b)).Bound (Finset.univ.sup (f a))
      (∑ σ, Asymptotic.const u (J.mass * (b-a) * (s σ + 7))) :=
    Read.bound_finset_sup fun σ _ =>
      SectorTap.tap_floor_bound L hab (hs σ) (z σ) (ht σ) (hm σ)
  rw [Finset.mul_sum,map_sum]
  refine (hb.sup_right (Read.tap (up b) (fun _ => r))).mono (Read.le_iff.mpr ?_)
    (sup_le ?_ le_sup_right)
  · intro W y hy
    rw [World.sees_sup, World.sees_finset_sup, World.sees_tap] at hy
    have hc : W.At (up b) (fun i w σ => m σ (y i w)) :=
      World.at_pi.mpr fun σ =>
        (World.sees_tap.mp (hy.1.2 σ (Finset.mem_univ _))).2
    refine World.sees_tap.mpr ⟨hy.1.1, (hy.2.2.pair hc).of_factors ?_⟩
    exact .of_forall fun _ _ _ he =>
      decode213 x hP r est hp (congrArg Prod.fst he)
        (fun σ => congrFun (congrArg Prod.snd he) σ)
  · refine Finset.sup_le fun σ _ => Read.le_iff.mpr fun W y hy => ?_
    rw [World.sees_sup,World.sees_tap,World.sees_tap] at hy
    have hr := hy.2.2.cool (b := up a) (fun _ => by simpa using hab)
    refine World.sees_tap.mpr ⟨hy.1.1, (hy.1.2.pair hr).of_factors ?_⟩
    refine .of_forall fun i w v he => ?_
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    simp only [m,z,residue213,h₁,h₂]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.residue213
#print axioms Erdos366.Skeleton.Neutral.lattice213
#print axioms Erdos366.Skeleton.Neutral.decode213
#print axioms Erdos366.Skeleton.Neutral.floor213
