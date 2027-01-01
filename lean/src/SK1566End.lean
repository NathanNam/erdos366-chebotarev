import SK1551End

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


open Finset Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
variable (M : Rows d) (j : Fin (Count d)) (g : Gal(E/ℚ)) (l : ℝ)

def levels1566 := univ.filter fun a : Fin (Fintype.card L) =>
  j ∈ pivots (jetSubspace d M 1 g l (a.val+1))

def order1566 := (levels1566 d M j g l).card

omit [IsGalois ℚ E] in
theorem monotone1566 {a b : ℕ} (hle : a ≤ b)
    (hj : j ∈ pivots (jetSubspace d M 1 g l b)) :
    j ∈ pivots (jetSubspace d M 1 g l a) := by
  obtain ⟨v,hv,nz,h⟩ := (mem_filter.mp hj).2
  refine mem_filter.mpr ⟨mem_univ _,v,?_,nz,h⟩
  suffices hle' : jetSubspace d M 1 g l b ≤ jetSubspace d M 1 g l a from hle' hv
  unfold jetSubspace
  apply Submodule.span_mono
  rintro r ⟨i,hi,he⟩
  exact ⟨i,hle.trans hi,he⟩

omit [IsGalois ℚ E] in
theorem limit1566 : order1566 d M j g l ≤ Fintype.card L := by
  exact (card_le_univ _).trans (le_of_eq (Fintype.card_fin _))

omit [IsGalois ℚ E] in
theorem largest1566 (hp : 0 < order1566 d M j g l) :
    j ∈ pivots (jetSubspace d M 1 g l (order1566 d M j g l)) := by
  let B := levels1566 d M j g l
  by_contra hn
  have sm (x : ↥B) : x.val.val < B.card - 1 := by
    have he := (mem_filter.mp x.property).2
    have hl : ¬ B.card ≤ x.val.val+1 := fun h => hn (monotone1566 d M j g l h he)
    omega
  let f : ↥B → Fin (B.card - 1) := fun x => ⟨_,sm x⟩
  have inj : Function.Injective f := fun x y e =>
    Subtype.ext (Fin.ext (show x.val.val = y.val.val from
      congrArg (fun i : Fin (B.card - 1) => i.val) e))
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_fin] at h
  change 0 < B.card at hp
  omega

omit [IsGalois ℚ E] in
theorem priced1566 :
    deduction d M j =
      ∑ σ : Gal(E/ℚ), ∑ m : Fin d.mesh.N, 
        (order1566 d M j σ ((d.mesh.z m.val+d.mesh.z (m.val+1))/2):ℝ) *
          Real.log (d.mesh.z (m.val+1)/d.mesh.z m.val) := by
  unfold deduction
  refine sum_congr rfl fun σ _ => sum_congr rfl fun m _ => ?_
  dsimp only [order1566,levels1566]
  rw [← sum_filter,sum_const,nsmul_eq_mul]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.levels1566
#print axioms Erdos366.Skeleton.Neutral.order1566
#print axioms Erdos366.Skeleton.Neutral.monotone1566
#print axioms Erdos366.Skeleton.Neutral.limit1566
#print axioms Erdos366.Skeleton.Neutral.largest1566
#print axioms Erdos366.Skeleton.Neutral.priced1566
