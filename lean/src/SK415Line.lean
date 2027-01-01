import SK414End
import SK398End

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
variable {A K : Type} [CommRing A] [Field K] (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v) (φ : A →+* K) {R : ℝ} {N : ℕ}
    (e : Fin (N+1) → A) (r : Fin (N+1) → Aˣ) (t : Fin N → Aˣ)
    (J g : Fin N → A)
set_option maxHeartbeats 6800000

theorem prefix415 (hj : ∀ i, v (φ (J i)) = 1) (he : ∀ i, v (φ (e i)) ≤ 1)
    (j : Fin (N+1)) : v (φ (prefix407 e J j)) ≤ 1 := by
  rw [(products410 e v φ J hj j).2,prod333,map_prod,map_prod]
  exact prod_le_one₀ (fun _ _ => v.nonneg _) (fun i _ => he i)

include hv in
theorem line415 (hR : 1 ≤ R) (hj : ∀ i, v (φ (J i)) = 1)
    (he : ∀ i, v (φ (e i)) ≤ 1) (hs : splits414 v φ e r t J g R)
    (a : Fin (N+1) → A) (B : Fin N → A) (y : A)
    (ha : ∀ j, v (φ (a j)) ≤ 1) (hB : ∀ i, v (φ (B i)) ≤ R)
    (hy : y - ∑ j, prefix407 e J j * a j = ∑ i, debit408 e r t J g i * B i) :
    v (φ y) ≤ 1 := by
  rw [sub_eq_iff_eq_add.mp hy,map_add,map_sum,map_sum]
  apply add393 v hv
  · apply sum398 v hv
    intro i
    obtain ⟨hh,hlt⟩ := hs i 1 1 (φ (B i)) (map_one _) one_ne_zero
      (by rw [inv_one,map_one]; exact hR) (hB i)
    rw [map_mul,hh,mul_one,mul_one]
    exact product393 v (prefix415 v φ e J hj he _) hlt.le
  · apply sum398 v hv
    intro j
    rw [map_mul]
    exact product393 v (prefix415 v φ e J hj he _) (ha j)

include hv in
theorem local415 {F X W I L : Type} [Field F] [Field W] {A₀ : Env X}
    (P : WindowPrice.Mux W A₀ L I N) (b : ℝ) (Y : Rig F (P.Assign b) P.Term)
    (f : MvPolynomial (Var (P.Assign b) P.Term) F →+* A)
    (x : P.Assign b) (i : I) (j : Fin (N+1))
    (hz : ∀ l : P.Piece i,
      v (φ (f (MvPolynomial.X (.inl ⟨i,j,some l⟩)))) ≤ 1) :
    v (φ (local333 P b Y f x i j)) ≤ 1 := by
  have hc (p : P.Term i) : v (φ (f (MvPolynomial.C (Y.coeff i p x)))) ≤ 1 :=
    abv_le_one_of_isIntegral hv (map_isIntegral_int φ
      (map_isIntegral_int f (map_isIntegral_int MvPolynomial.C (Y.integral i p x))))
  rw [local333,map_add,map_sum]
  apply add393 v hv (hc _)
  apply sum398 v hv
  intro l
  rw [map_mul]
  exact product393 v (hz _) (hc _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prefix415
#print axioms Erdos366.Skeleton.Neutral.line415
#print axioms Erdos366.Skeleton.Neutral.local415
