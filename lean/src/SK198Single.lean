import SK198SingleMatch
import SK198Columns
import SK198Occ
import SK198Extract5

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.ManyBlocks Erdos366.BlockFlag Erdos366.HeadBlock
open Erdos366.Leading Erdos366.SourceLists Erdos366.Cells
open OAI.NumberTheory.Beal.Jets MeasureTheory
variable (b : Stage d) (p : Nat.Primes) (v : PPlace E p.val)
  (B : Erdos366.ManyBlocks.Plan (Fintype.card (Option S)) (Fintype.card (Coord n S)))
  (R : Bases (𝓞 E) B)
local notation "e₀" => Erdos366.SplitDigits.incl v.val
local notation "Y₀" => listData182 d b v.val e₀

/-- Restrict the ambient flag to its scalar column. The inverse basis
used in the volume is the identity over the entire prism ring. -/
theorem singleBasis198 {A C : Type} [CommRing A] [CommRing C] (φ : A →+* C)
    (M : Mat 1 A) (hM : IsUnit M) (hone : ∀ i j, M i j = 1) :
    outside φ M hM = LinearEquiv.refl _ _ := by
  have hmap : M.map φ = 1 := by
    ext i j
    rw [Matrix.map_apply,hone,map_one,Matrix.one_apply,ite_eq_left (Subsingleton.elim i j)]
  apply LinearEquiv.symm_bijective.injective
  apply LinearEquiv.ext
  intro z
  change Matrix.toLin' (M.map φ) z = z
  simp [hmap]

/-- Exact volume of one scalar head in the source. Column order is
fixed by the owner equality, row order is inherited from the graph,
and all occurrences are retained. -/
theorem single198 (ho : owner B = blockOrder182 d b)
    (hw : shifted B 0 = w d b p v ∘ b.yOrd.symm)
    (hf : (assemble B R).val = (flag d b p v).submatrix b.yOrd.symm b.yOrd.symm)
    (hb : padded d b) (hfin : ∀ u ∈ Erdos366.Cells.base v.val.resPrime, Finite (Occ Y₀ u))
    (s : S) :
    leadingVolume B ((prism v.val.resPrime).const E) R Y₀ (rank182 d (some s)).val =
      fullContactAt (d.mesh.z 0) d.mesh.M v (d.scalar s) := by
  let j := rank182 d (some s)
  let e : Fin 1 ≃ {i // owner B i = j.val} := columns198 d b B ho (some s)
  have he (i : Fin 1) : (e i).val = b.yOrd (.inr s) := rfl
  let φ := (prism v.val.resPrime).const E
  obtain ⟨hX,hread⟩ := orderedExtract198 B R j.val j.isLt e
  have hone (i k : Fin 1) :
      (assemble B R).val.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e) i k = 1 := by
    simp [hf,he,flag]
  have hu₀ (u : ℝ) : (fun x => u * shifted B 0 (e x).val) = 0 := by
    funext i
    rw [hw,Function.comp_apply,he,Equiv.symm_apply_apply]
    simp [w]
  rw [← singleCost198 d s p v]
  unfold leadingVolume
  apply setIntegral_congr_fun measurableSet_Ico
  intro u hu
  apply congrArg (fun z : ℝ => z/u^2)
  let := hfin u hu
  let := Fintype.ofFinite (Occ Y₀ u)
  obtain ⟨hi,hlead⟩ := hread φ (placeAt Y₀ u) (orderAt Y₀ u) (blockAt Y₀ u) (rowAt Y₀ u)
    (triangular198 d b p v B ho hb hu)
  rw [lead,dite_eq_left (hfin u hu)]
  refine (hlead u).trans ?_
  rw [singleBasis198 φ _ hX hone,hu₀]
  exact singleSigned198 d b p v s (lt_of_lt_of_le one_pos hu.1) _ hi
    (fun _ _ => rfl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.singleBasis198
#print axioms Erdos366.Skeleton.Neutral.single198
