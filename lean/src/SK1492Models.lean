import SK1492Table
import SK1492Directions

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
open Finset WindowPrice Profile Gauss ScaledModel Erdos366.Chain Erdos366.Register Erdos366.Noise
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 5400000
set_option maxRecDepth 32000
variable {K X : Type} [Field K] [NumberField K] {A : Env X}

variable [Fintype X] [Nonempty X] (R : Rows X)
  (a : List (Tap1162 R.env)) (b : List (Tap K R.env × ℝ))
  {m : ℕ} (r : Fin m → Slot1492 K R.env)
  (k : ℝ)

def onTable1492 (F : Family1475 (table1492 R a r k)) : Sheet1492 K :=
  ⟨_,F,lattice1492 R a b r k⟩

theorem view1492 (F : Family1475 (table1492 R a r k))
    (B : Test K R.env)
    (h : ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (g : Factor),
      (rescale1492 g B).read L = short1492 a L g ⊔ long1492 b L g) :
    (onTable1492 R a b r k F).models (B + cmds1492 R r k) := by
  intro v κ L _ g
  change (rev1492 g).val * Asymptotic.st (raw1439 L (table1492 R a r k)
    (lattice1492 R a b r k) 0 0 (rev1492 g)).cost =
    (rev1492 g).val * Asymptotic.st ((rescale1492 g (B + cmds1492 R r k)).read L).cost
  rw [map_add,Test.read_add,h,cmdsRead1492]
  erw [rawTable1492 R a b r k L g 0]
  rfl

theorem support1492 (F : Family1475 (table1492 R a r 0))
    (B : Test K R.env) (V : Finset (FinPlace K))
    (h : (B + cmds1492 R r 0).Covered V) :
    (onTable1492 R a b r 0 F).admissible V := by
  refine ⟨directions1492 _ _,?_⟩
  intro i x w hx
  by_contra hw
  simp only [Test.Covered,cmds1492,Slot1492.cmd,Test.all_add,Test.all_sum,Test.all_win] at h
  have hd := h.2 i (mem_univ i) w hw
  change 1 < w.abv (((r i).w.x x : K) / ((r i).w.d : K)) at hx
  rw [map_div₀,hd,div_one] at hx
  exact hx.not_ge (w.abv_le_one _)

theorem bump1492 (F : Family1475 (table1492 R a r 0)) (F' : Family1475 (table1492 R a r k))
    (h : ∀ i, F.r i = (r i).mode) :
    below1492 (onTable1492 R a b r 0 F) (onTable1492 R a b r k F') k := by
  intro v L _ w g
  let δ := shift1476 F k w
  let U := table1492 R a r 0
  let Y := lattice1492 R a b r 0
  let U' := table1492 R a r k
  let Y' := lattice1492 R a b r k
  have hr : @LE.le (Read L.series (fun _ => R.env)) _
      (raw1439 L U Y 0 δ (rev1492 g))
      (raw1439 L U' Y' 0 0 (rev1492 g) : Read L.series (fun _ => R.env)) := by
    dsimp only [U,Y,U',Y']
    erw [rawTable1492 R a b r 0 L g δ, rawTable1492 R a b r k L g 0]
    refine sup_le_sup le_rfl (Finset.sup_le fun i hi => le_trans ?_ (le_sup hi))
    have he : δ i = (r i).slope k w := by
      dsimp only [δ,shift1476,Slot1492.slope]
      erw [h i]
      cases (r i).mode <;> rfl
    simp only [Win.slope_zero,Pi.zero_apply,zero_add,he]
    apply Win.read_mono_top L
    intro z hz
    rw [zero_div,add_zero]
    exact endpoint1492 (r i) k w g hz
  change (rev1492 g).val * Asymptotic.st (raw1439 L U Y 0 δ (rev1492 g)).cost ≤
    (rev1492 g).val * Asymptotic.st (raw1439 L U' Y' 0 0 (rev1492 g)).cost
  apply mul_le_mul_of_nonneg_left _ (rev1492 g).property.le
  rw [← Asymptotic.const_le (u:=L.U),standard1439 U L Y 0 δ,standard1439 U' L Y' 0 0]
  exact Read.cost_mono hr


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.onTable1492
#print axioms Erdos366.Skeleton.Neutral.view1492
#print axioms Erdos366.Skeleton.Neutral.support1492
#print axioms Erdos366.Skeleton.Neutral.bump1492
