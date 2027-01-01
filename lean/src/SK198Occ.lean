import SK182Stage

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

def fibre198 {p' : Nat.Primes} {m : ℕ} (Y : Data p' E m) (u : ℝ)
    (t : Erdos366.Layer.Slot p' E) :
    SourceLists.Idx (readList Y u t) ≃ Erdos366.Flag.Fibre (placeAt Y u) t where
  toFun a := ⟨⟨t,a⟩,rfl⟩
  invFun z := Eq.rec (motive := fun s _ => SourceLists.Idx (readList Y u s)) z.val.2 z.property
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨s,a⟩,h⟩; change s = t at h; subst s; rfl

theorem triangular198 (ho : owner B = blockOrder182 d b) (hb : padded d b)
    {u : ℝ} (hu : u ∈ Erdos366.Cells.base v.val.resPrime) :
    Triangular B (placeAt Y₀ u) (blockAt Y₀ u) (rowAt Y₀ u) := by
  apply join_slots B _ _ _ (fun t => SourceLists.Idx (readList Y₀ u t))
    (fun t => labels (readList Y₀ u t)) (fun t => coeffs (readList Y₀ u t))
    (fun t => (fibre198 Y₀ u t).symm) (fun t => (fibre198 Y₀ u t).symm.injective)
  · intro t i
    obtain ⟨j,rfl⟩ := (fibre198 Y₀ u t).surjective i
    rw [Equiv.symm_apply_apply]
    rfl
  · intro t i
    obtain ⟨j,rfl⟩ := (fibre198 Y₀ u t).surjective i
    rw [Equiv.symm_apply_apply]
    rfl
  intro t
  have hu' : 0 < u := lt_of_lt_of_le one_pos hu.1
  have hp : 0 < (v.val.resPrime.val:ℝ) := by exact_mod_cast v.val.resPrime.property.pos
  exact (conditions182 d b v.val e₀ B ho hb t.2 _ (mul_pos (zpow_pos hp t.1) hu')).2.2.2.2

theorem finite198 (hd : d.Regular) (ho : owner B = blockOrder182 d b) (hb : padded d b) :
    ∀ u ∈ Erdos366.Cells.base v.val.resPrime, Finite (Occ Y₀ u) := by
  let G := fun (_ : Unit) => tag (v := v.val) e₀ (tileG182 d)
  obtain ⟨γ,_,c,T,A,_,hr⟩ := realize_all B (tileQ182 d) (tilePos182 d b) (graphRows182 d b)
    G (fun _ => Y₀) (fun _ => listStep182 d b v.val e₀ hd)
    (fun _ => conditions182 d b v.val e₀ B ho hb)
  exact fun u hu => occ_finite (G ()) (tileQ182 d) Y₀ u c (T ()) (A ()) (hr ()).2.2 hu

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fibre198
#print axioms Erdos366.Skeleton.Neutral.triangular198
#print axioms Erdos366.Skeleton.Neutral.finite198
