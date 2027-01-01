import SK198Symmetric
import SK198Match
import SK198Join
import SK198Extract5
import SK198Columns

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
open Erdos366.Leading Erdos366.SourceLists Erdos366.Fibres Erdos366.Cells
open OAI.NumberTheory.Beal.Jets MeasureTheory
variable (b : Stage d) (p : Nat.Primes) (v : PPlace E p.val)
  (B : Erdos366.ManyBlocks.Plan (Fintype.card (Option S)) (Fintype.card (Coord n S)))
  (R : Bases (𝓞 E) B)
local notation "e₀" => Erdos366.SplitDigits.incl v.val
local notation "Y₀" => listData182 d b v.val e₀

open Global366.RealLocal Erdos366.Flag

theorem symmetric198 (he : Even n) (ho : owner B = blockOrder182 d b)
    (hw : shifted B 0 = w d b p v ∘ b.yOrd.symm)
    (hf : (assemble B R).val = (flag d b p v).submatrix b.yOrd.symm b.yOrd.symm)
    (hi : inputs d b) (hfin : ∀ u ∈ Erdos366.Cells.base v.val.resPrime, Finite (Occ Y₀ u)) :
    leadingVolume B ((prism v.val.resPrime).const E) R Y₀ (rank182 d none).val =
      vol p (Jet.integrand (b.Y p v)) := by
  obtain ⟨v',hv⟩ := v
  have hp : p = v'.resPrime := Subtype.ext hv.symm
  subst p
  let p := v'.resPrime
  let v : PPlace E p.val := ⟨v',rfl⟩
  let t := b.family p v
  let T := b.Y p v
  let Y := listData182 d b v' (Erdos366.SplitDigits.incl v')
  let j := rank182 d none
  let e : Fin (n+1) ≃ {i // owner B i = j.val} := columns198 d b B ho none
  have hcol (i : Fin (n+1)) : (e i).val = b.yOrd (.inl i) := rfl
  let φ := (prism p).const E
  obtain ⟨hX,hread⟩ := orderedExtract198 B R j.val j.isLt e
  have hm : (assemble B R).val.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e) =
      matrix198 t.f n E := by
    ext k l
    rw [hf,Matrix.submatrix_apply,Function.comp_apply,Function.comp_apply,hcol,hcol,
      Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    rfl
  have hM : IsUnit (matrix198 t.f n E) := hm ▸ hX
  have ht (u : ℝ) : (fun k => u * shifted B 0 (e k).val) =
      fun k => u * (t.w * Real.log p.val * ((k.val:ℝ) - (n:ℝ)/2)) := by
    funext k
    rw [hw,Function.comp_apply,hcol,Equiv.symm_apply_apply]
    rfl
  unfold leadingVolume vol avg
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ico
  intro u hu
  have h₀ : 1 ≤ u := hu.1
  let := hfin u hu
  let := Fintype.ofFinite (Occ Y u)
  obtain ⟨hli, hr⟩ := hread φ (placeAt Y u) (Erdos366.Leading.orderAt Y u)
    (blockAt Y u) (rowAt Y u) (triangular198 d b p v B ho hi.2.2.2.1 hu)
  dsimp only
  rw [← mul_div_assoc,mul_comm (Real.log _)]
  apply congrArg (fun z : ℝ => z/u^2)
  rw [lead,dite_eq_left (hfin u hu)]
  refine (hr u).trans ?_
  rw [sameOutside198 φ hX hM hm,ht]
  refine Eq.trans ?_ (sourceCost198 v t x y d.form.c d.form.d T he d.form.unimodular
    (hi.2.2.1 p v) (hi.1.1 p v).2.1 hM h₀)
  exact matchCost198 _ _ _ _ _ _ _ hli
    (originalFree198 v x y d.form.c d.form.d T d.form.unimodular) _
    (forward198 d b v' T.branches hu) (backward198 d b v' T.branches hu)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.symmetric198
