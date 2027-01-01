import SK1154End
import SK1062End
import A57Rows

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


open Finset Matrix MvPolynomial Erdos366.Hermite
open OAI.NumberTheory.Transcendence.Tensor
set_option maxHeartbeats 2600000
set_option maxRecDepth 56000
variable {D X : Type} [Fintype D] (L : PriceModel)
    (b : ℕ) (x : X → D → L.K)

def box1167 : Leg L X :=
  ∑ i : D, finite991 L (fun u => x u i) (Fintype.card D * (b^2-1))

theorem monomial1167 (k : D → Fin (Fintype.card D * (b^2-1)+1)) :
    (fun u => ∏ i, x u i ^ (k i).val) ∈ (box1167 L b x).space := by
  let f := fun i => (fun u => x u i) ^ (k i).val
  have he : (fun u => ∏ i, x u i ^ (k i).val) = ∏ i, f i := by
    funext u
    rw [prod_apply]
    rfl
  rw [he]
  exact Leg.prod_mem_sum univ
    (M:=fun i => finite991 L (fun u => x u i) (Fintype.card D * (b^2-1)))
    (f:=f) (fun i _ => (generated991 L _ _).mem (k i))

variable [DecidableEq D] [Algebra ℚ L.K]
theorem hermite1167 (hq : ∀ q, algebraMap ℚ L.K q ∈ L.int)
    (B : Matrix D D L.K) (r : D → L.K) (Z : Matrix D D L.K)
    (a : L.K) (ha : a ∈ L.int) (hb : ∀ i j, B i j ∈ L.int)
    (hr : ∀ i, r i ∈ L.int) (hz : ∀ i j, Z i j ∈ L.int)
    {n : ℕ} (hn : n+1 = b^2) (k : D → Fin (n+1)) :
    (fun u => a^b * hermiteR b
      (fun i => x u i + (∑ j, B i j * x u j) + r i) Z (order1115 k)) ∈
      (box1167 L b x).space := by
  obtain ⟨T,hT,he⟩ := Erdos366.Affine.integral_rows L.int B r hq Z hz a ha b hb hr
  let j := fun i => Fin.cast hn (k i)
  let f := fun t : D → Fin (Fintype.card D * (b^2-1)+1) =>
    fun u => ∏ i, x u i ^ (t i).val
  have eq : (fun u => a^b * hermiteR b
      (fun i => x u i + (∑ w, B i w * x u w) + r i) Z (order1115 k)) =
      ∑ t, T j t • f t := by
    funext u
    rw [Finset.sum_apply]
    exact (congrFun (he (x u)) j).symm
  rw [eq]
  exact Submodule.sum_mem _ fun t _ => L.smul_mem (hT j t) (monomial1167 L b x t)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.box1167
#print axioms Erdos366.Skeleton.Neutral.monomial1167
#print axioms Erdos366.Skeleton.Neutral.hermite1167
