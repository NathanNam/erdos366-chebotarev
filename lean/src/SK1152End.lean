import SK1151End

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


open Gauss MvPolynomial Erdos366.Hermite Finset
open OAI.NumberTheory.Transcendence.Tensor
set_option maxHeartbeats 3200000
set_option maxRecDepth 66000
variable {Λ X F ν : Type} [Field F] [Algebra ℚ F] [Fintype Λ] {D : Λ → Type}
    [∀ a, Fintype (D a)] [Finite X] {n : ℕ}
    (L : PriceModel) [Algebra ℚ L.K] (σ : F →+* L.K) (z : Option ν → L.K)
    (p : ∀ a, D a → Fin (n+1) → ν) (b : ℕ)
    (Y : ∀ a, X → D a → MvPolynomial (Option ν) F)
    (Z : ∀ a, Matrix (D a) (D a) (MvPolynomial ν F))

def product1152 (u : X) (k : ∀ a, D a → Fin (n+1)) :=
  ∏ a, block1115 (p a) b (Y a u) (Z a) (k a)

theorem productMem1152 (hq : ∀ q : ℚ, L.av (algebraMap ℚ L.K q) ≤ 1)
    (hy : ∀ a i u, L.av (eval₂Hom σ z (Y a u i)) ≤ 1)
    (hZ : ∀ a i j, L.av (eval₂Hom σ z (twist250 (Z a) i j)) ≤ 1)
    (hm : ∀ a i j, L.av (z (some (p a i j))) ≤ 1) (k : ∀ a, D a → Fin (n+1)) :
    (fun u => eval₂Hom σ z (product1152 p b Y Z u k)) ∈
      (∑ a, powers1151 L σ z (Y a)).space := by
  let f := fun a u => eval₂Hom σ z (block1115 (p a) b (Y a u) (Z a) (k a))
  have he : (fun u => eval₂Hom σ z (product1152 p b Y Z u k)) = ∏ a, f a := by
    funext u
    rw [product1152,map_prod,prod_apply]
  rw [he]
  exact Leg.prod_mem_sum univ (M:=fun a => powers1151 L σ z (Y a)) (f:=f)
    fun a _ => member1151 L σ z (p a) b (Y a) (Z a) hq (hy a) (hZ a) (hm a) (k a)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.product1152
#print axioms Erdos366.Skeleton.Neutral.productMem1152
