import SK1152End
import SK1153End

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


open Gauss MvPolynomial Erdos366.Hermite
set_option maxHeartbeats 5200000
set_option maxRecDepth 82000
variable {Λ X F J : Type} [Field F] [Fintype Λ] {D : Λ → Type} [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (T : Trial F J X)
    (r : ∀ a, D a → Fin (N a+1) → X → F) (n : ℕ) (H : ℝ)
    (hr : ∀ a i k u, IsIntegral ℤ (r a i k u))


variable [Algebra ℚ F] (b : ℕ) (Y : ∀ a, X → D a → MvPolynomial (Option (Layout1106 D N J n)) F)
    (Z : ∀ a, Matrix (D a) (D a) (MvPolynomial (Layout1106 D N J n) F))



open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable [Finite X] (L₀ : PriceModel) [Algebra ℚ L₀.K] (σ : F →+* L₀.K)
    (z : Option (Layout1106 D N J n) → L₀.K)

def right1154 (hr : ∀ a i k u, IsIntegral ℤ (r a i k u)) : Trial F (Layout1106 D N J n) X :=
  actual1102 T.env T.tap (fun e : Σ a, D a => N e.1) (path1106 N)
    (fun e => r e.1 e.2) (mark1106 N) H (fun _ _ => T.sep _ _)
    (fun e => hr e.1 e.2)

theorem arrayMember1154 (A : Body L₀ X)
    (hA : A.Gen (T.gears.mapCoeff (eval₂Hom σ (z ∘ some ∘ aux1106 N))))
    (hq : ∀ q : ℚ, L₀.av (algebraMap ℚ L₀.K q) ≤ 1)
    (hy : ∀ a i u, L₀.av (eval₂Hom σ z (Y a u i)) ≤ 1)
    (hZ : ∀ a i j, L₀.av (eval₂Hom σ z (twist250 (Z a) i j)) ≤ 1)
    (hm : ∀ a i j, L₀.av (z (some (marker1117 N n a i j))) ≤ 1) :
    (deform197 (joint1106 N T r n H hr) (array1118 N T r n H hr b Y Z)).mapCoeff (eval₂Hom σ z) ∈
      (A + (∑ a, powers1151 L₀ σ z (Y a)).atSite (up H)).lower := by
  let T₁ := embed1105 T (aux1106 (D:=D) (n:=n) N)
  let R := right1154 N T r n H hr
  let g := fun (u : X) (k : T₁.gears.idx) =>
    eval₂Hom σ (z ∘ some ∘ aux1106 N) (T.gears.coeff u k)
  let h := fun (u : X) (k : R.gears.idx) =>
    eval₂Hom σ z (product1152 (marker1117 (D:=D) (J:=J) N n) b Y Z u (fun a i => k ⟨a,i⟩))
  have hh := fold392 R (up H) (fun _ => rfl) (∑ a, powers1151 L₀ σ z (Y a)) h
    (fun k => productMem1152 L₀ σ z (marker1117 (D:=D) (J:=J) N n) b Y Z hq hy hZ hm (fun a i => k ⟨a,i⟩))
  refine placed1153 T₁ R L₀ A _ g h hA hh
    (fun u k => eval₂Hom σ z (array1118 N T r n H hr b Y Z u k)) ?_
  intro u k
  simp only [array1118,map_mul,eval₂Hom_rename]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.right1154
#print axioms Erdos366.Skeleton.Neutral.arrayMember1154
