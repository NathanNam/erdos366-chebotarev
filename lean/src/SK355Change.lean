import SK354Read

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component
open Finset
set_option maxHeartbeats 1500000
variable (x y c z : E) (g : Aut E) (U : S → S → Prop)
  (w : S → S → ℕ) (L : P → Coord n S → E) (τ : E →ₐ[ℚ] ℂ)

def absoluteDet355 {D : Type} [Fintype D] (A : Matrix D D E) := A.det

omit [IsGalois ℚ E] [NumberField E] in
theorem sub355 {D I : Type} [Fintype D] [Fintype I] (A : Matrix D D E) (p : I ≃ D) :
    absoluteDet355 (A.submatrix p p) = absoluteDet355 A :=
  Matrix.det_submatrix_equiv_self p A

variable (r : Equiv.Perm S) {o o' : Coord n S → ℕ} {q : P → ℕ} {b : ℕ}

def relabel355 (r : Equiv.Perm S) (n : ℕ) : Equiv.Perm (Coord n S) :=
  Equiv.sumCongr (Equiv.refl _) r

def active355 (r : Equiv.Perm S) (b : ℕ) (ho : ∀ i, o' i = o (relabel355 r n i)) :
    {i // b ≤ o' i} ≃ {i // b ≤ o i} :=
  (relabel355 r n).subtypeEquiv (fun i => by rw [ho])

omit [IsGalois ℚ E] [Fintype P] in
theorem reindex355 (hr : ∀ i, U i (r i)) (ho : ∀ i, o' i = o (relabel355 r n i))
    (e : Pairing q o b) :
    rawDet (first354 U r ∘ L) x y c z g q o' b ((active355 r b ho).trans e) =
      rawDet L x y c z g q o b e := by
  let p := active355 r b ho
  let A := minor (atLevel q L b) e (fun j => readAt x y c z g j.val)
  have h : minor (atLevel q (first354 U r ∘ L) b) (p.trans e)
      (fun j => readAt x y c z g j.val) = A.submatrix p p := by
    ext i j
    exact lift354 x y c z g U r hr (L (e (p i)).val) j.val
  change absoluteDet355 (minor (atLevel q (first354 U r ∘ L) b) (p.trans e) (fun j => readAt x y c z g j.val)) = absoluteDet355 A
  rw [h,sub355]

omit [IsGalois ℚ E] [Fintype P] in
theorem absolute355 (hr : ∀ i, U i (r i)) (ho : ∀ i, o' i = o (relabel355 r n i))
    (e : Pairing q o b) (e' : Pairing q o' b) :
    ‖τ (rawDet (first354 U r ∘ L) x y c z g q o' b e')‖ =
      ‖τ (rawDet L x y c z g q o b e)‖ := by
  rw [← reindex355 x y c z g U L r hr ho e]
  exact raw352 g _ x y c z τ rfl rfl _ _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.absoluteDet355
#print axioms Erdos366.Skeleton.Neutral.sub355
#print axioms Erdos366.Skeleton.Neutral.relabel355
#print axioms Erdos366.Skeleton.Neutral.active355
#print axioms Erdos366.Skeleton.Neutral.reindex355
#print axioms Erdos366.Skeleton.Neutral.absolute355
