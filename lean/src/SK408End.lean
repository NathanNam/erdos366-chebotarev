import SK408Fixed
import SK392End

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


open Finset Gauss PowerPrice
variable {K X J F L : Type} [Field K] [Field F] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ) (R : Rig F (P.Assign b) P.Term)
    [CommRing L] (φ : MvPolynomial (Var (P.Assign b) P.Term) F →+* L)
set_option maxHeartbeats 7200000

def variables408 (u : Fin N → L) (i : Fin 2) (p : P.Term i) : L :=
  prefix407 (edge333 P b φ i) u p.1 *
    p.2.elim 1 (fun a => φ (MvPolynomial.X (.inl ⟨i,p.1,some a⟩)))

theorem signal408 (u : Fin N → L) (i : Fin 2) (x : P.Assign b) :
    R.signal (φ.comp MvPolynomial.C) (variables408 P b φ u) i x =
      ∑ j : Fin (N+1), prefix407 (edge333 P b φ i) u j * local333 P b R φ x i j := by
  unfold Rig.signal WindowPrice.Mux.Term
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_option,local333,mul_add,mul_sum]
  congr 1
  · simp [variables408]
  · refine sum_congr rfl fun l _ => ?_
    simp [variables408,mul_assoc]

theorem pair408 (n : ℕ) (D : L) (U : P.Assign b → Data382 L N) (x₀ : P.Assign b)
    (hc : ∀ x, (U x).c = (U x₀).c) (hd : ∀ x, (U x).C = (U x₀).C)
    (hr : ∀ x, (U x).r = (U x₀).r) (hs : ∀ x, (U x).s = (U x₀).s)
    (ht : ∀ x, (U x).t = (U x₀).t) :
    let V := U x₀
    let e := edge333 P b φ
    let j := common408 n D V.c V.C (e 0) (e 1) V.r V.s V.t
    let g := scalar408 n D V.c V.C (e 0) (e 1) V.r V.s V.t
    let z := variables408 P b φ j
    ∀ x, let a := pair382 P b R φ n D x (U x)
         (a.u - R.signal (φ.comp MvPolynomial.C) z 0 x =
           ∑ i, debit408 (e 0) V.r V.t j g i * (U x).B i) ∧
         (a.v - R.signal (φ.comp MvPolynomial.C) z 1 x =
           ∑ i, debit408 (e 1) V.s V.t j g i * (U x).H i) := by
  intro V e j g z x
  dsimp only [pair382,z]
  rw [hc x,hd x,hr x,hs x,ht x,signal408,signal408]
  exact split408 n D V.c V.C (e 0) (e 1) V.r V.s V.t (U x).H (U x).B
    (local333 P b R φ x 0) (local333 P b R φ x 1)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.variables408
#print axioms Erdos366.Skeleton.Neutral.signal408
#print axioms Erdos366.Skeleton.Neutral.pair408
