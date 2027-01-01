import SK211HProfiles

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


open Erdos366.Rho Erdos366.Sep Erdos366.Raise Erdos366.SplitDigits
open OAI.NumberTheory.Beal.Profile

/-- A resonant order-q low jet at floor a supplies the first-order
high lid. Both use the same quotient and root index. This includes
equality at both cell endpoints, and the coefficient q is unrestricted. -/
theorem high211 {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (I : Sector)
    (g : Gal(E/ℚ)) (D : Band) {a z u w : ℝ} {q N r s : ℕ}
    (hκ : 0 < κ) (hv : v.abv (discr E) = 1) (hq : 1 ≤ q) (hn : 1 ≤ N)
    (hr : q+N-1 ≤ r) (hs : r < s) (ha : 0 ≤ a) (hz : 0 ≤ z) (hu : 0 < u)
    (hl : u ≤ D.lo / v.resPrime.val) (hh : D.hi / v.resPrime.val ≤ w)
    (hcost : (q:ℝ)*Real.log v.resPrime.val ≤ z * D.lo)
    (hf : D.hi*a + (q:ℝ)*Real.log v.resPrime.val ≤ Erdos366.Rho.top v.resPrime N r s)
    (he : w*z ≤ Erdos366.Rho.top v.resPrime N r s) :
    arithmetic Z I (incl v) (frob v * g) 0 1 r s (D.lid 0 a ((q:ℝ)*Real.log v.resPrime.val)) ≤
      arithmetic Z I (incl v) g a q r s (rise 0 z (Set.Ico u w)) := by
  have hp : 1 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  have hc := mul_nonneg (Nat.cast_nonneg q) (Real.log_pos hp).le
  obtain ⟨hA,hF,hc'⟩ := highProfile211 D ha hc hf
  have hJ := raise_floor Z I (incl v) (frob v * g) ha hκ hs hn
    (by omega : 0 < r) (by omega : 1+N-1 ≤ r) D.isBand hA
  rw [hF] at hJ
  have hlim := hc'.mono fun _ ht =>
    ht.trans ((le_add_of_nonneg_left (mul_nonneg D.hi_pos.le ha)).trans hf)
  have hO := Erdos366.Frob.ordinary Z I (incl v) (frob v) g ⟨v,rfl⟩
    (incl211 v) (Erdos366.Frob.arith_chosen v) (simple211 hv) a hκ hq hn hr hs
    (D.window_lid ..) hlim hc'
  have hL := lowProfile211 hu hz he
  obtain ⟨hR,hle⟩ := fitProfile211 D (zero_lt_one.trans hp) hz hu hl hh hcost he
  exact (le_sup_left.trans_eq hJ).trans (hO.trans
    (Erdos366.Scalar.smaller Z I (incl v) r s a g hκ hq hn le_rfl hr hs
      (isBand_Ico hu w) hL hR hle))

/-- The low reading may instead be supplied at zero floor and joined
to an exact tap through a. -/
theorem highFloor211 {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (I : Sector)
    (g : Gal(E/ℚ)) (D : Band) {a z u w : ℝ} {q N r s : ℕ}
    (hκ : 0 < κ) (hv : v.abv (discr E) = 1) (hq : 1 ≤ q) (hn : 1 ≤ N)
    (hr : q+N-1 ≤ r) (hs : r < s) (ha : 0 ≤ a) (hz : 0 ≤ z) (hu : 0 < u)
    (hl : u ≤ D.lo / v.resPrime.val) (hh : D.hi / v.resPrime.val ≤ w)
    (hcost : (q:ℝ)*Real.log v.resPrime.val ≤ z * D.lo)
    (hf : D.hi*a + (q:ℝ)*Real.log v.resPrime.val ≤ Erdos366.Rho.top v.resPrime N r s)
    (he : w*(a+z) ≤ Erdos366.Rho.top v.resPrime N r s) :
    arithmetic Z I (incl v) (frob v * g) 0 1 r s (D.lid 0 a ((q:ℝ)*Real.log v.resPrime.val)) ≤
      arithmetic Z I (incl v) g 0 q r s (rise 0 (a+z) (Set.Ico u w)) ⊔ Probe.tap (up a) := by
  have hw : 0 ≤ w := (div_nonneg D.hi_pos.le (Nat.cast_nonneg _)).trans hh
  have he' := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) hw).trans he
  have hJ := raise_floor Z I (incl v) g ha hκ hs hn (by omega : 0 < r)
    hr (isBand_Ico hu w) (lowProfile211 hu (add_nonneg ha hz) he)
  have hlower : lowered (a-0) (rise 0 (a+z) (Set.Ico u w)) = rise 0 z (Set.Ico u w) := by
    funext t
    unfold lowered
    rw [sub_zero]
    by_cases ht : t ∈ Set.Ico u w
    · rw [rise_of_mem _ _ ht,rise_of_mem _ _ ht,max_eq_right (add_nonneg ha hz),
        add_sub_cancel_left]
    · rw [rise_of_notMem _ _ ht,rise_of_notMem _ _ ht,max_eq_left (sub_nonpos.mpr ha)]
  rw [hlower] at hJ
  exact (high211 Z I g D hκ hv hq hn hr hs ha hz hu hl hh hcost hf he').trans_eq hJ.symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.high211
#print axioms Erdos366.Skeleton.Neutral.highFloor211
