import SK1199End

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


open MeasureTheory Real Profile Sensor Asymptotic ScaledModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 9300000
set_option maxRecDepth 85000
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) [L.WindowLaws] (I : Cut)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)} {y : ∀ j, X j → L.R j}
    (hy : ∀ᶠ j in L.U, (A j).Typed I.I (y j))

omit [L.WindowLaws] in
theorem delta1200 {t d : Asymptotic L.U} {u v : ℝ}
    (h : t ≤ Asymptotic.const L.U u) (k : -t ≤ Asymptotic.const L.U u)
    (hd : Asymptotic.const L.U (st d) = d) (hv : |st d + v| ≤ u/2) :
    Asymptotic.const L.U (st (t + d)) = t + d ∧ |st (t + d) + v| ≤ u + u/2 := by
  have lo := neg_le_neg k
  rw [neg_neg,← map_neg] at lo
  have he := const_st lo h
  rw [map_add,map_add,hd,he]
  have lower := const_le.mp (lo.trans_eq he.symm)
  have upper := const_le.mp (he.le.trans h)
  refine ⟨rfl,?_⟩
  rw [add_assoc]
  exact (abs_add_le _ _).trans (add_le_add (abs_le.mpr ⟨lower,upper⟩) hv)

include hy in
theorem piece1200 (B : Band) (h a α β c C : ℝ)
    (ha : |a| + 2*|α|/B.lo ≤ C) (hb : |a| + 2*|β|/B.lo ≤ C)
    (ht : |h-a| + 2*|c|/B.lo ≤ C)
    (hx : |h| + 2*|α+c|/B.lo ≤ C) (hz : |h| + 2*|β-c|/B.hi ≤ C) :
    ∀ᶠ S : ℝ in atTop, ∀ W : Read L.series A,
      let f := clipped1198 (S^2) S h a B.lo B.hi α β c
      let R : Read L.series A := (L.view I .id 0 f).read y
      let T : Read L.series A := (L.view I .id 0 (B.lid 0 (h-a) c)).read y
      let D := (W ⊔ R).cost - (W ⊔ T).cost + change1197 L I.J h B.lo B.hi α β c S
      Asymptotic.const L.U (st D) = D ∧
      |st D + I.J.mass * (α/B.lo + β/B.hi + c*(1/B.lo-1/B.hi))| ≤
        I.J.mass * (48*C^2/S) := by
  filter_upwards [eventually_ge_atTop (1:ℝ), compare1199 L I hy B h a α β c C ha hb ht,
    integrated1197 L I.J h _ _ α β c C B.pos B.lt hx hz] with S hS he hd W f R T D
  obtain ⟨k,k'⟩ := he (S^2) (by nlinarith)
  have hl := sub_le_iff_le_add'.mpr (k.sup_left W).cost
  have hu := sub_le_iff_le_add'.mpr (k'.sup_left W).cost
  rw [← neg_sub] at hu
  have hv := hd.2.trans_eq (show I.J.mass * (16*C^2/S) =
      I.J.mass * (32*C^2/S)/2 by ring)
  have hh := delta1200 L hl hu hd.1 hv
  exact ⟨hh.1,hh.2.trans_eq (by ring)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.delta1200
#print axioms Erdos366.Skeleton.Neutral.piece1200
