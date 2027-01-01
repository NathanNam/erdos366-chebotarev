import SK1149End
import SK392Leg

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
open OAI.NumberTheory.Transcendence.Tensor
set_option maxHeartbeats 1900000
set_option maxRecDepth 60000
variable {X D F ν : Type} [Field F] [Algebra ℚ F] [Fintype D] [Finite X] {n : ℕ}
    (L : PriceModel) [Algebra ℚ L.K] (σ : F →+* L.K) (z : Option ν → L.K)
    (p : D → Fin (n+1) → ν) (b : ℕ)
    (Y : X → D → MvPolynomial (Option ν) F) (Z : Matrix D D (MvPolynomial ν F))

def powers1151 :=
  ∑ i, Leg.power L (fun u => eval₂Hom σ z (Y u i))

theorem member1151 (hq : ∀ q : ℚ, L.av (algebraMap ℚ L.K q) ≤ 1)
    (hy : ∀ i u, L.av (eval₂Hom σ z (Y u i)) ≤ 1)
    (hZ : ∀ i j, L.av (eval₂Hom σ z (twist250 Z i j)) ≤ 1)
    (hm : ∀ i j, L.av (z (some (p i j))) ≤ 1) (k : D → Fin (n+1)) :
    (fun u => eval₂Hom σ z (block1115 p b (Y u) Z k)) ∈
      (powers1151 L σ z Y).space := by
  let m := fun i => marker1102 p (z ∘ some) i (k i)
  have hn (i) : L.av (m i) ≤ 1 := by
    unfold m marker1102
    split
    · rw [map_one]
    exact hm i _
  have he (u : X) :
      eval₂Hom σ z (block1115 p b (Y u) Z k) =
        (∏ i, m i) * hermiteR b (eval₂Hom σ z ∘ Y u)
          ((twist250 Z).map (eval₂Hom σ z)) (order1115 k) := by
    rw [block1115,map_mul,hermiteR_map,eval₂Hom_rename,map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold mark1115 m marker1102
    split <;> simp
  simp only [he]
  exact leg392 hq b (fun i u => eval₂Hom σ z (Y u i))
    ((twist250 Z).map (eval₂Hom σ z)) hy hZ m hn (order1115 k)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.powers1151
#print axioms Erdos366.Skeleton.Neutral.member1151
