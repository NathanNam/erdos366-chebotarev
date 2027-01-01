import SK201Cover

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


open WindowPrice Erdos366.Skeleton.ShortRows
open OAI.NumberTheory.Beal.NeutralSubstitution
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
  {m : ℕ} (R : Sheets201 E S n m) {δ : ℝ} (hδ : 0 < δ)
  (k : Option S × Gal(E/ℚ) → Fin m → ℕ)

open Finset

/-- This upper bound allows *arbitrary* overlap between bands. -/
theorem unionCost202 {I J : Type} [DecidableEq J] (F : I → Finset J)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (s : Finset I) :
    ∑ j ∈ s.biUnion F, w j ≤ ∑ i ∈ s, ∑ j ∈ F i, w j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert,sum_insert hi]
    have hU : (∑ j ∈ F i ∪ s.biUnion F, w j) + (∑ j ∈ F i ∩ s.biUnion F, w j) =
        (∑ j ∈ F i, w j) + (∑ j ∈ s.biUnion F, w j) := sum_union_inter
    linarith only [hU,ih,
      sum_nonneg (s := F i ∩ s.biUnion F) (f := w) (fun j _ => hw j)]

omit [IsGalois ℚ E] in
theorem fibreWeight202 (Q : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ v ∈ fibres177 E Q, v.place.weight * f v.resPrime =
    ∑ p ∈ Q, f p := by
  rw [sumFibres177]
  refine sum_congr rfl fun p _ => ?_
  conv_rhs => rw [← one_mul (f p),← Global366.sum_weights E p,Finset.sum_mul]
  exact sum_congr rfl fun v _ =>
    congrArg (v.val.place.weight * ·) (congrArg f (Subtype.ext v.property : v.val.resPrime = p))

def resSet202 (D : Mesh) {J : Type} [Fintype J] (ρ : ℝ) (f : J → Fin m → ℕ) :=
  univ.biUnion fun z => univ.biUnion fun i => (finiteResonant183 D (ρ^(f z i)) ρ).toFinset

theorem subset202 (ρ : ℝ) :
    extra201 d b a k ρ ⊆ fibres177 E (resSet202 d.mesh ρ k) := by
  intro v hv
  obtain ⟨h,hout⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨p,hp,hv⟩ := Finset.mem_biUnion.mp h
  obtain ⟨z,_,hi⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨i,_,hu⟩ := Finset.mem_biUnion.mp hi
  rcases Finset.mem_union.mp hu with hpr | hr
  · exact (hout (Finset.mem_biUnion.mpr ⟨p,Finset.mem_union_left _ hpr,hv⟩)).elim
  exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_biUnion.mpr
    ⟨z,mem_univ _,Finset.mem_biUnion.mpr ⟨i,mem_univ _,hr⟩⟩,hv⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.unionCost202
#print axioms Erdos366.Skeleton.Neutral.fibreWeight202
#print axioms Erdos366.Skeleton.Neutral.resSet202
#print axioms Erdos366.Skeleton.Neutral.subset202
