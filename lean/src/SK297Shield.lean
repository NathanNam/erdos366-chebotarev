import SK291End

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


open Gauss Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators
variable {F B ν X : Type} [Field F] [Field B]
  (Y : Gauss.Trial F ν X) (j₀ : ∀ s, Y.idx s) (hj : ∀ s x, Y.coeff s (j₀ s) x = 1)
  (U : Finset ν) (m : ℕ)

def mask297 : MvPolynomial ν F := (∏ i ∈ U, MvPolynomial.X i)^m

def mult297 (s : Y.S) (j : Y.idx s) : MvPolynomial ν F :=
  if j = j₀ s then 1 else mask297 U m

/-- Reserve enough powers to clear inverse phases at every nonconstant
index. The distinguished constant in each leg is left unchanged. -/
def shield297 : Gauss.Trial F ν X where
  env := Y.env
  tap := Y.tap
  S := Y.S
  idx := Y.idx
  site := Y.site
  coeff s j x := mult297 Y j₀ U m s j * Y.coeff s j x
  sep := Y.sep
  unit s := ⟨j₀ s, fun x => by simp [mult297,hj]⟩
  integral s j x := by
    apply mul_mem _ (Y.integral s j x)
    unfold mult297
    split
    · exact one_mem _
    exact pow_mem (prod_mem fun _ _ => intPoly_X _) _

variable [Finite ν] {a : Arena F B} {p : PriceAt B}

theorem unit297 (w : ν → ℝ) (hw : ∀ i ∈ U, w i = 0) (ha : a.Generic p)
    (s : Y.S) (j : Y.idx s) :
    p.av (a.eval w (mult297 Y j₀ U m s j)) = 1 := by
  unfold mult297
  split
  · rw [map_one,map_one]
  rw [mask297,map_pow,map_pow,map_prod,map_prod]
  have hh : (∏ i ∈ U, p.av (a.eval w (MvPolynomial.X i))) = 1 := by
    apply prod_eq_one
    intro i hi
    rw [Arena.eval, MvPolynomial.eval₂Hom_X',ha.av_x,hw i hi,neg_zero,Real.exp_zero]
  rw [hh,one_pow]

theorem leg297 (w : ν → ℝ) (hw : ∀ i ∈ U, w i = 0) (ha : a.Generic p)
    (s : Y.S) :
    (shield297 Y j₀ hj U m).leg a p w s = Y.leg a p w s := by
  let f := fun (j : Y.idx s) (x : X) => a.eval w (Y.coeff s j x)
  let g := fun j => a.eval w (mult297 Y j₀ U m s j)
  have hh : (Y.leg a p w s).Gen (fun j => (1 : p.lab.K) • f j) := by
    simpa only [one_smul] using Y.gen_leg a p w s
  have hr : (Y.leg a p w s).Gen (fun j => g j • f j) := by
    apply hh.rescale
    intro j
    rw [map_one]
    exact unit297 Y j₀ U m w hw ha s j
  apply ((shield297 Y j₀ hj U m).gen_leg a p w s).unique
  change (Y.leg a p w s).Gen (fun j x => a.eval w (mult297 Y j₀ U m s j * Y.coeff s j x))
  simp_rw [map_mul]
  exact hr

attribute [local instance] Cone.costs
theorem same297 [Finite X] (w : ν → ℝ) (hw : ∀ i ∈ U, w i = 0) (ha : a.Generic p) :
    (shield297 Y j₀ hj U m).price a p w = Y.price a p w := by
  unfold Trial.price Trial.body
  change (Body.view p.lab Y.tap +
    ∑ s : Y.S, ((shield297 Y j₀ hj U m).leg a p w s).atSite (Y.site s)).cost Y.env = _
  simp_rw [leg297 Y j₀ hj U m w hw ha]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mask297
#print axioms Erdos366.Skeleton.Neutral.mult297
#print axioms Erdos366.Skeleton.Neutral.shield297
#print axioms Erdos366.Skeleton.Neutral.unit297
#print axioms Erdos366.Skeleton.Neutral.leg297
#print axioms Erdos366.Skeleton.Neutral.same297
