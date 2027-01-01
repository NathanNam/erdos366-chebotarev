import SK1167Actual
import SK1104End
import SK1168Clear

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


open Finset Gauss MvPolynomial
attribute [local instance] Cone.costs
set_option maxHeartbeats 6500000
set_option maxRecDepth 68000
variable {X : Type}

theorem scalar1183 (L : PriceModel) (f : X → L.K) (n : ℕ) {s : L.K}
    (hs : s ∈ L.int) :
    finite991 L (fun x => s * f x) n ≤ finite991 L f n := by
  apply (generated991 L _ _).le
  intro k
  have h := (finite991 L f n).space.smul_mem (⟨s^k.val,L.int.pow_mem hs k.val⟩ : L.int)
    ((generated991 L f n).mem k)
  refine Eq.mpr (congrArg (fun g => g ∈ (finite991 L f n).space) ?_) h
  funext x
  change (s * f x)^k.val = s^k.val * (f x)^k.val
  exact mul_pow _ _ _

theorem unit1183 (L : PriceModel) (f : X → L.K) (n : ℕ) {s : L.K}
    (hs : s ∈ L.int) (ht : s⁻¹ ∈ L.int) (hn : s ≠ 0) :
    finite991 L (fun x => s * f x) n = finite991 L f n := by
  refine le_antisymm (scalar1183 L f n hs) ?_
  simpa only [inv_mul_cancel_left₀ hn] using
    scalar1183 L (fun x => s * f x) n ht

variable {A B I ν : Type} [Field A] [Field B] [Fintype I]
  (T : Trial A ν X) (P : I → X → MvPolynomial ν A) (n : I → ℕ) (H : I → Plane)
  (d : ℕ) (hd : ∀ i x, C (d:A) * P i x ∈ intPoly ν A)

def power1183 : Trial A ν X where
  env := T.env
  tap := T.tap
  S := I
  idx := fun i => Fin (n i + 1)
  site := H
  coeff i k x := (C (d:A) * P i x) ^ k.val
  sep := T.sep
  unit _ := ⟨0,fun _ => pow_zero _⟩
  integral i k x := (intPoly ν A).pow_mem (hd i x) k.val

variable [Finite ν] (Q : Arena A B) (p : PriceAt B) (w : ν → ℝ)

theorem leg1183 (i : I) :
    (power1183 T P n H d hd).leg Q p w i =
    finite991 p.lab (fun x => (d:B) * Q.eval w (P i x)) (n i) := by
  apply ((power1183 T P n H d hd).gen_leg Q p w i).unique
  change (finite991 p.lab (fun x => (d:B) * Q.eval w (P i x)) (n i)).Gen
    (fun k : Fin (n i+1) => fun x => Q.eval w ((C (d:A) * P i x) ^ k.val))
  have h : Q.eval w (C (d:A)) = (d:B) := by simp [Arena.eval]
  simp only [map_pow,map_mul,h]
  exact generated991 p.lab (fun x => (d:B) * Q.eval w (P i x)) (n i)

def body1183 [Finite X] : Body p.lab X :=
  T.body Q p w + ∑ i, (finite991 p.lab (fun x => Q.eval w (P i x)) (n i)).atSite (H i)

variable [Finite X] [Nonempty X]
theorem smaller1183 :
    (append1104 T (power1183 T P n H d hd)).price Q p w ≤
    (body1183 T P n H Q p w).cost T.env := by
  refine Costs.cost_mono T.env ((append1104 T (power1183 T P n H d hd)).body_sep Q p w)
    ((T.body_sep Q p w).add_right _) ?_
  rw [appendBody1104,body1183]
  apply add_le_add le_rfl
  refine sum_le_sum fun i _ => ?_
  refine Leg.atSite_mono ((leg1183 T P n H d hd Q p w i).le.trans ?_) (H i)
  exact scalar1183 p.lab (fun x => Q.eval w (P i x)) (n i)
    (natCast_mem p.lab.int d)

omit [Nonempty X] in
theorem unchanged1183 (hn : (d:B) ≠ 0) (ht : (d:B)⁻¹ ∈ p.lab.int) :
    (append1104 T (power1183 T P n H d hd)).price Q p w =
    (body1183 T P n H Q p w).cost T.env := by
  unfold Trial.price
  rw [appendBody1104,body1183]
  have h : ∀ i : I, (power1183 T P n H d hd).leg Q p w i =
      finite991 p.lab (fun x => Q.eval w (P i x)) (n i) := fun i =>
    (leg1183 T P n H d hd Q p w i).trans
      (unit1183 p.lab _ _ (natCast_mem p.lab.int d) ht hn)
  change (T.body Q p w + ∑ i : I, ((power1183 T P n H d hd).leg Q p w i).atSite
    (H i)).cost T.env = _
  simp only [h]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scalar1183
#print axioms Erdos366.Skeleton.Neutral.unit1183
#print axioms Erdos366.Skeleton.Neutral.power1183
#print axioms Erdos366.Skeleton.Neutral.leg1183
#print axioms Erdos366.Skeleton.Neutral.body1183
#print axioms Erdos366.Skeleton.Neutral.smaller1183
#print axioms Erdos366.Skeleton.Neutral.unchanged1183
