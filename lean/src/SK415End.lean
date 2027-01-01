import SK415Line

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

include hv in
theorem pair415 {F X W L : Type} [Field F] [Field W] {A₀ : Env X}
    (P : WindowPrice.Mux W A₀ L (Fin 2) N) (b : ℝ) (Y : Rig F (P.Assign b) P.Term)
    (f : MvPolynomial (Var (P.Assign b) P.Term) F →+* A)
    (n : ℕ) (D : A) (x : P.Assign b) (U : Data382 A N)
    (hR : 1 ≤ R)
    (hc : ∀ i, v (φ (U.c i)) ≤ R) (hC : ∀ i, v (φ (U.C i)) ≤ R)
    (hH : ∀ i, v (φ (U.H i)) ≤ R) (hB : ∀ i, v (φ (U.B i)) ≤ R)
    (hr : ∀ j, v (φ (U.r j)) ≤ R) (hr' : ∀ j, v (φ (↑(U.r j)⁻¹:A)) ≤ R)
    (hs : ∀ j, v (φ (U.s j)) ≤ R) (hs' : ∀ j, v (φ (↑(U.s j)⁻¹:A)) ≤ R)
    (ht : ∀ i, v (φ (U.t i)) ≤ R) (ht' : ∀ i, v (φ (↑(U.t i)⁻¹:A)) ≤ R)
    (hn : ∀ (i : Fin 2) (j : Fin (N+1)) (l : P.Piece i),
      v (φ (f (MvPolynomial.X (.inl ⟨i,j,some l⟩)))) ≤ 1) :
    let p := edge333 P b f
    (∀ i j, φ (p i j) ≠ 0 ∧ max 1 (v (φ D))*v (φ (p i j))*R^11 < 1) →
    ∀ i, v (φ (line382 (pair382 P b Y f n D x U) i)) ≤ 1 := by
  intro p hp
  have he (i j) : v (φ (p i j)) ≤ 1 := by
    have h := small412 v hv (p:=φ (p i j)) hR
      (le_mul_of_one_le_right (v.nonneg _) (one_le_pow₀ hR)) (hp i j).2
    exact (le_mul_of_one_le_right (v.nonneg _) hR).trans h.1.le
  obtain ⟨hj,hu,hw⟩ := paired414 v φ D (p 0) U.r U.t hv n U.c U.C (p 1) U.s
    hR hc hC hr hr' hs hs' ht ht' (hp 0) (hp 1)
  let a := local333 P b Y f x
  have ha (i j) : v (φ (a i j)) ≤ 1 := local415 v hv φ P b Y f x i j (hn i j)
  have h := split408 n D U.c U.C (p 0) (p 1) U.r U.s U.t U.H U.B (a 0) (a 1)
  intro i
  fin_cases i
  · exact line415 v hv φ (p 0) U.r U.t _ _ hR hj (he 0) hu (a 0) U.B _ (ha 0) hB h.1
  · exact line415 v hv φ (p 1) U.s U.t _ _ hR hj (he 1) hw (a 1) U.H _ (ha 1) hH h.2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pair415
