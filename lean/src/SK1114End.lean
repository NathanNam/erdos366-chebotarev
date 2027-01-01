import SK1113End
import SK250Twist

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


open Matrix MvPolynomial Erdos366.Hermite
set_option maxHeartbeats 1650000
set_option maxRecDepth 45000
variable {H D K F ν X : Type} [Fintype D] [DecidableEq D] [Fintype H]
    [Field K] [Field F] {N : ℕ} (W : Plan692 H D N) {φ : K →+* ℂ}
    (R : Run692 K W φ) (ι : K →+* F) (m : Edge1074 D N → ν)
    (a c : D → Fin (N+1) → X → F)
local notation "P₀" => MvPolynomial (Option ν) F
local notation "f₀" => (MvPolynomial.C.comp ι : K →+* P₀)
local notation "t₀" => (MvPolynomial.X none : P₀)

theorem atRay1114 (u : X) (i : D) :
    atOne (ray1113 W R ι m a c u i) = chain1101 (wire1113 m i) (a i) u := by
  obtain ⟨p,h⟩ := residue1113 W R ι m a c u i
  have ht : atOne t₀ = 1 := by
    change Polynomial.eval 1 (optionEquivLeft F ν (MvPolynomial.X none)) = _
    rw [optionEquivLeft_X_none,Polynomial.eval_X]
  have he := congrArg atOne h
  rw [map_sub,map_mul,map_sub,map_one,ht,sub_self,zero_mul,sub_eq_zero] at he
  exact he.trans (padSpecialize226 _)

variable {B : Type} [Field B] (τ : F →+* B) (z : Option ν → B)

omit [Fintype D] [DecidableEq D] in
theorem back1114 (u : X) :
    (fun k => eval₂Hom τ z ∘ reverse1111 (point1113 a u) k) =
      backward1057 (fun j : Fin N => fun i => τ (a i j.castSucc u)) := by
  funext k i
  unfold reverse1111 backward1057
  simp only [Function.comp_apply]
  split <;> simp [point1113]

theorem atValue1114 (u : X) :
    let f := τ.comp ι
    let y := z ∘ some ∘ m ∘ align1074 W
    eval₂Hom τ z ∘ ray1113 W R ι m a c u =
      line674 f y (z none)
        (backward1057 (fun j : Fin N => fun i => τ (a i j.castSucc u)))
        (backward1057 (fun j : Fin N => fun i => τ (c i j.castSucc u)))
        (fun i => τ (a i (Fin.last N) u)) R.ps W.e (R.B.map f) (eval₂ f y ∘ R.r) := by
  intro f y
  have hf : (eval₂Hom τ z).comp f₀ = f := by ext; simp [f]
  have hy : eval₂Hom τ z ∘ axes1113 W m = y := by
    funext i
    simp [axes1113,y]
  have he : (eval₂Hom τ z).comp (eval₂Hom f₀ (axes1113 W m)) = eval₂Hom f y := by
    ext <;> simp [axes1113,y,f]
  have hm : (R.B.map f₀).map (eval₂Hom τ z) = R.B.map f :=
    Matrix.ext fun i j => DFunLike.congr_fun hf (R.B i j)
  have hr : eval₂Hom τ z ∘ (eval₂Hom f₀ (axes1113 W m) ∘ R.r) = eval₂ f y ∘ R.r :=
    funext fun i => DFunLike.congr_fun he (R.r i)
  simp only [ray1113,lineMap674,hf,hy,eval₂Hom_X',back1114,hm,hr]
  congr 1
  funext i
  simp [point1113]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.atRay1114
#print axioms Erdos366.Skeleton.Neutral.back1114
#print axioms Erdos366.Skeleton.Neutral.atValue1114
