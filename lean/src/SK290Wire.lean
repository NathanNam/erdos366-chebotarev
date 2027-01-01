import SK226Cold
import SK289End
import SK288End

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


open Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped BigOperators
variable {F B ν μ X : Type} [Field F] [Field B] (Y : Gauss.Trial F ν X)
  (path : ν → Finset μ)

/-- Each old coordinate is the product of an indicated set of new coordinates. -/
def send290 {C : Type} [CommMonoid C] (z : μ → C) (i : ν) : C :=
  ∏ j ∈ path i, z j

def bind290 : MvPolynomial ν F →+* MvPolynomial μ F :=
  MvPolynomial.eval₂Hom MvPolynomial.C (send290 path MvPolynomial.X)

theorem integral290 {P : MvPolynomial ν F} (h : P ∈ intPoly ν F) :
    bind290 path P ∈ intPoly μ F := by
  obtain ⟨G,rfl⟩ := h
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C,bind290,MvPolynomial.eval₂Hom_C]
    exact intPoly_C a.2
  | add f g hf hg =>
    rw [map_add,map_add]
    exact (intPoly μ F).add_mem hf hg
  | mul_X f j hf =>
    rw [map_mul,map_mul,MvPolynomial.map_X]
    refine (intPoly μ F).mul_mem hf ?_
    simp [bind290,send290]
    exact (intPoly μ F).prod_mem fun _ _ => intPoly_X _

def recode290 : Gauss.Trial F μ X where
  env := Y.env
  tap := Y.tap
  S := Y.S
  idx := Y.idx
  site := Y.site
  coeff := fun s j x => bind290 path (Y.coeff s j x)
  sep := Y.sep
  unit := by
    intro s
    obtain ⟨j,hj⟩ := Y.unit s
    exact ⟨j,fun x => by rw [hj,map_one]⟩
  integral := fun s j x => integral290 path (Y.integral s j x)

theorem eval290 (σ : F →+* B) (z : μ → B) (P : MvPolynomial ν F) :
    MvPolynomial.eval₂Hom σ z (bind290 path P) =
      MvPolynomial.eval₂Hom σ (send290 path z) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [bind290]
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,map_mul,hf]
    simp [bind290,send290]

theorem tape290 [Finite X] (R : Rows X) (r : ℝ) :
    ((recode290 Y path).tape R r).total = bind290 path ∘ (Y.tape R r).total := by
  let := Fintype.ofFinite X
  funext j
  erw [Fam.total_apply, Function.comp_apply, Fam.total_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (Fam.view (MvPolynomial μ F) (Y.listen R r)).coeff x j.1 *
    (∏ s, bind290 path (Y.coeff s (j.2 s) x)) =
    bind290 path ((Fam.view (MvPolynomial ν F) (Y.listen R r)).coeff x j.1 *
      (∏ s, Y.coeff s (j.2 s) x))
  rw [map_mul,map_prod]
  dsimp only [Fam.view, Fam.basis]
  split
  · rw [map_one]
  · rw [map_zero]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.send290
#print axioms Erdos366.Skeleton.Neutral.bind290
#print axioms Erdos366.Skeleton.Neutral.integral290
#print axioms Erdos366.Skeleton.Neutral.recode290
#print axioms Erdos366.Skeleton.Neutral.eval290
#print axioms Erdos366.Skeleton.Neutral.tape290
