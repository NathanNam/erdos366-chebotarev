import SK1502End
import DE12Path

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


open Erdos366.RegisterGate Erdos366.ShadowGate

omit [IsGalois ℚ E] [Fintype L] in
theorem encode1511 (R : List (Entry L E)) (hd : R.Nodup)
    (ht : ∀ r ∈ R, r.height = marker G)
    (hw : ∀ r ∈ R, 0 < Erdos366.UniformStep.width r) :
    ∃ U : Labels E L, R.Perm (list1502 G 1 one_pos U) := by
  have strict (r : Entry L E) (hr : r ∈ R) : r.lo < r.hi := by
    have hpos := r.pos.trans_le r.order
    exact (one_lt_div r.pos).mp ((Real.log_pos_iff (div_pos hpos r.pos).le).mp (hw r hr))
  let pack : {r // r ∈ R} → L × Gal(E/ℚ) × Band := fun r =>
    (r.val.leaf, r.val.aut, ⟨r.val.lo, r.val.hi, r.val.pos, strict r.val r.property⟩)
  have hpack : entry1502 G 1 one_pos ∘ pack = Subtype.val := by
    funext r
    rcases r with ⟨⟨l,σ,a,b,h,ha,hb,hh⟩,hr⟩
    have he := ht _ hr
    change h = marker G at he
    subst h
    simp only [Function.comp_apply, pack, entry1502, one_mul]
  let S := R.attach.map pack
  have hback : S.map (entry1502 G 1 one_pos) = R := by
    unfold S
    rw [List.map_map, hpack, List.attach_map_subtype_val]
  have hs : S.Nodup := List.Nodup.of_map (entry1502 G 1 one_pos) (by rw [hback]; exact hd)
  refine ⟨S.toFinset, ?_⟩
  have hp := (List.toFinset_toList hs).symm.map (entry1502 G 1 one_pos)
  rw [hback] at hp
  exact hp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.encode1511
