import SK1567End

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


open Finset Real Global366.GainLink.Packet
set_option maxRecDepth 15000
variable {K : Type} [Fintype K] (M : K → Rows d) (j : K → Fin (Count d))
  (c : K → ℝ) (hc : ∀ k, 0 < c k)

def cells1568 (g : Gal(E/ℚ)) : Finset (K × Fin d.mesh.N) :=
  univ.filter fun i => i.2 ∈ live1567 d (M i.1) (j i.1) g

def band1568 (i : K × Fin d.mesh.N) : Band :=
  (piece1567 d i.2).scale (c i.1) (hc i.1)

def depth1568 (g : Gal(E/ℚ)) (i : K × Fin d.mesh.N) :=
  order1566 d (M i.1) (j i.1) g (middle1567 d i.2)

omit [IsGalois ℚ E] in
theorem tall1568 (g : Gal(E/ℚ)) {i : K × Fin d.mesh.N} (hi : i ∈ cells1568 d M j g) :
    depth1568 d M j g i ∈ Set.Icc 1 (Fintype.card L) ∧
    j i.1 ∈ pivots (jetSubspace d (M i.1) 1 g (middle1567 d i.2) (depth1568 d M j g i)) := by
  have h := (mem_filter.mp (mem_filter.mp hi).2).2
  exact ⟨⟨h,limit1566 d _ _ _ _⟩,largest1566 d _ _ _ _ h⟩

omit [IsGalois ℚ E] [Fintype K] in
theorem same1568 {i l : K × Fin d.mesh.N} (hil : i ≠ l) (he : i.1 = l.1) :
    Disjoint (band1568 d c hc i : Set ℝ) (band1568 d c hc l : Set ℝ) := by
  rcases i with ⟨k,i⟩
  rcases l with ⟨k',l⟩
  change k = k' at he
  subst k'
  exact disjoint1567 d (c k) (hc k) (show i ≠ l from fun e => hil (by rw [e]))

omit [IsGalois ℚ E] in
theorem sum1568 :
    (∑ g : Gal(E/ℚ), ∑ i ∈ cells1568 d M j g,
       (depth1568 d M j g i:ℝ) * (band1568 d c hc i).len) =
      ∑ k, deduction d (M k) (j k) := by
  calc
    _ = ∑ g : Gal(E/ℚ), ∑ k : K, ∑ m ∈ live1567 d (M k) (j k) g,
          (order1566 d (M k) (j k) g (middle1567 d m):ℝ) *
            ((piece1567 d m).scale (c k) (hc k)).len := by
      refine sum_congr rfl fun g _ => ?_
      unfold cells1568
      rw [sum_filter,Fintype.sum_prod_type]
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_filter]
      simp [depth1568, band1568]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => credit1567 d (M k) (j k) (c k) (hc k)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cells1568
#print axioms Erdos366.Skeleton.Neutral.band1568
#print axioms Erdos366.Skeleton.Neutral.depth1568
#print axioms Erdos366.Skeleton.Neutral.tall1568
#print axioms Erdos366.Skeleton.Neutral.same1568
#print axioms Erdos366.Skeleton.Neutral.sum1568
