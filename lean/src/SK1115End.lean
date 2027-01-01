import SK1114End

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


open MvPolynomial Erdos366.Hermite
set_option maxHeartbeats 1700000
set_option maxRecDepth 42000
variable {D F ν : Type} [Fintype D] [Field F] [Algebra ℚ F] {n : ℕ}
    (p : D → Fin (n+1) → ν) (b : ℕ)
    (Y : D → MvPolynomial (Option ν) F) (Z : Matrix D D (MvPolynomial ν F))
    (k : D → Fin (n+1))

def order1115 : D →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (k i).val

def mark1115 (i : D) : MvPolynomial ν F :=
  if (k i).val = 0 then 1 else MvPolynomial.X (p i (k i))

def block1115 : MvPolynomial (Option ν) F :=
  rename some (∏ i, mark1115 (F:=F) p k i) * hermiteR b Y (twist250 Z) (order1115 k)

theorem recover1115 [DecidableEq D] (w : D → MvPolynomial ν F)
    (h : ∀ i, atOne (Y i) = w i) :
    atOne (block1115 p b Y Z k) = ∏ i, mark1115 p k i * w i ^ (k i).val := by
  rw [block1115,map_mul,hermiteR_specialize _ _ _ _ _ (twistOne250 Z),Finset.prod_mul_distrib]
  have hm (Q : MvPolynomial ν F) : atOne (rename some Q) = Q := padSpecialize226 Q
  simp only [hm,h]
  rfl

theorem evaluate1115 {B : Type} [Field B] [Algebra ℚ B] (σ : F →+* B) (z : Option ν → B) :
    eval₂Hom σ z (block1115 p b Y Z k) =
      (∏ i, marker1102 p (z ∘ some) i (k i)) *
        hermiteR b (eval₂Hom σ z ∘ Y)
          ((1 - z none) • Z.map (eval₂Hom σ (z ∘ some))) (order1115 k) := by
  have hZ : (twist250 Z).map (eval₂Hom σ z) =
      (1-z none) • Z.map (eval₂Hom σ (z ∘ some)) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Matrix.map_apply,
      twist250,Matrix.of_apply,map_mul,map_sub,map_one,eval₂Hom_X',eval₂Hom_rename]
  rw [block1115,map_mul,hermiteR_map,hZ,eval₂Hom_rename,map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold marker1102 mark1115
  split <;> simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.order1115
#print axioms Erdos366.Skeleton.Neutral.mark1115
#print axioms Erdos366.Skeleton.Neutral.block1115
#print axioms Erdos366.Skeleton.Neutral.recover1115
#print axioms Erdos366.Skeleton.Neutral.evaluate1115
