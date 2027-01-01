import SK333Tel
import SK250Signals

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


open Gauss PowerPrice Finset
variable {K X J D F B : Type} [Field K] [Field F] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J D N) (b : ℝ) (R : Rig F (P.Assign b) P.Term)
    [CommRing B]


def edge333 (f : MvPolynomial (Var (P.Assign b) P.Term) F →+* B) (s : D) (i : Fin (N+1)) : B := f (MvPolynomial.X (pulse290 P b s i))

def local333 (f : MvPolynomial (Var (P.Assign b) P.Term) F →+* B) (x : P.Assign b) (s : D) (j : Fin (N+1)) : B :=
  f (MvPolynomial.C (R.coeff s (j,none) x)) + ∑ l : P.Piece s,
    f (MvPolynomial.X (.inl ⟨s,j,some l⟩)) * f (MvPolynomial.C (R.coeff s (j,some l) x))

theorem prefix333 (f : MvPolynomial (Var (P.Assign b) P.Term) F →+* B) (s : D) (j : Fin (N+1)) :
    f (∏ i ∈ prefix290 P b s j, MvPolynomial.X i) = prod333 (edge333 P b f s) j := by
  rw [map_prod,prefix290,prod_map]
  rfl

theorem signal333 (f : MvPolynomial (Var (P.Assign b) P.Term) F →+* B) (x : P.Assign b) (s : D) :
    f (bind290 (route290 P b) (signal250 R x s)) =
      ∑ j : Fin (N+1), prod333 (edge333 P b f s) j * local333 P b R f x s j := by
  unfold signal250 Rig.signal WindowPrice.Mux.Term
  rw [Fintype.sum_prod_type,map_sum,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_option,map_add,map_add,map_sum,map_sum,local333,mul_add,mul_sum]
  congr 1
  · simp only [sig,bind290,map_mul,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C,
      send290,route290,prefix333]
  · refine sum_congr rfl fun l _ => ?_
    simp only [sig,bind290,map_mul,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C,
      send290,route290,prod_insert (absent290 P b s j l),prefix333]
    ring

theorem chain333 (f : MvPolynomial (Var (P.Assign b) P.Term) F →+* B) (x : P.Assign b) (s : D) (w : B) (y : Fin (N+1) → B)
    (ht : y (Fin.last N) = local333 P b R f x s (Fin.last N))
    (hs : ∀ i : Fin N, w ∣ y i.castSucc -
      (local333 P b R f x s i.castSucc + edge333 P b f s i.succ * y i.succ)) :
    w ∣ edge333 P b f s 0*y 0 - f (bind290 (route290 P b) (signal250 R x s)) := by
  rw [signal333]
  exact anchored333 _ _ _ _ ht hs


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.edge333
#print axioms Erdos366.Skeleton.Neutral.local333
#print axioms Erdos366.Skeleton.Neutral.prefix333
#print axioms Erdos366.Skeleton.Neutral.signal333
#print axioms Erdos366.Skeleton.Neutral.chain333
