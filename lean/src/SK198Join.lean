import SK198Rows
import SK198Range
import SK198Occ
import SK198SingleOcc
import SK198Coker2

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


open Erdos366.Leading Erdos366.SourceLists Global366.GainLink.Packet
open Global366.GainLink Global366.SymStep OAI.NumberTheory.Beal.Jets
open Erdos366.Flag
variable (b : Stage d) (v : FinPlace E) (σ : Fin (Module.finrank ℚ E) ≃ Fontaine.Branch v.resPrime E)

omit [IsGalois ℚ E] in
theorem orderFin198 (u : ℝ) (i : Fin 8) (j : Fin (n+1)) (g : Gal(E/ℚ)) :
    finalOrders d.scalar n g (((v.resPrime.val:ℝ))^(i.val:ℤ) * u) (.inl j) =
    Change.profile v.resPrime u n (i,j) := by
  rw [zpow_natCast]
  rfl

theorem originEntry198 (u : ℝ) (hu : 0 < u) (i : Fin 8) (j : Fin (n+1))
    (g : Gal(E/ℚ)) (k : Fin (Module.finrank ℚ E)) (hg : branch182 v (Erdos366.SplitDigits.incl v) g = σ k)
    (hq : 0 < finalOrders d.scalar n g u (.inl j)) (l : Fin (n+1)) :
    d.rows.finalRows g u (.inl j) (.inl l) = (onBranches198 n (original198 ((Subtype.mk v rfl : PPlace E v.resPrime.val)) σ x y d.form.c d.form.d)) ((i,j),k) l := by
  have e : Source.pullback ((Subtype.mk v rfl : PPlace E v.resPrime.val)) (σ k) = g.symm := by
    rw [← hg, branchAt198, Source.pullback,Equiv.symm_apply_apply]
  rw [d.form.leading g u hu j hq l]
  dsimp only [onBranches198,original198]
  rw [e]
  rfl

variable {u : ℝ} (hu : u ∈ Erdos366.Cells.base v.resPrime)
include hu

theorem forward198 (i : ({i : Occ (listData182 d b v (Erdos366.SplitDigits.incl v)) u // blockAt (listData182 d b v (Erdos366.SplitDigits.incl v)) u i = (rank182 d none).val})) :
    ∃ j, placeAt (listData182 d b v (Erdos366.SplitDigits.incl v)) u i.val = slots198 σ n j ∧ 0 < (orders198 v.resPrime u n (Module.finrank ℚ E)) j ∧
      Erdos366.Leading.orderAt (listData182 d b v (Erdos366.SplitDigits.incl v)) u i.val = (orders198 v.resPrime u n (Module.finrank ℚ E)) j ∧ ((fun i : ({i : Occ (listData182 d b v (Erdos366.SplitDigits.incl v)) u // blockAt (listData182 d b v (Erdos366.SplitDigits.incl v)) u i = (rank182 d none).val}) => fun j : Fin (n+1) => rowAt (listData182 d b v (Erdos366.SplitDigits.incl v)) u i.val (b.yOrd (.inl j)))) i = (onBranches198 n (original198 ((Subtype.mk v rfl : PPlace E v.resPrime.val)) σ x y d.form.c d.form.d)) j := by
  have hu' := one_pos.trans_le hu.1
  obtain ⟨g,c,hg,hc,hi,hq,hr⟩ := occInfo198 d b v.resPrime ((Subtype.mk v rfl : PPlace E v.resPrime.val)) hu' i.val
  have hh : SlotEnergy.block c = none := (rank182 d).injective (Fin.ext (hc.symm.trans i.property))
  obtain ⟨j,rfl⟩ : ∃ j, c = Sum.inl j := by
    cases c with
    | inl j => exact ⟨j,rfl⟩
    | inr s => cases hh
  obtain ⟨a,ha⟩ := smallRange198 v.resPrime hu i.val.1.1 j hi
  obtain ⟨k,hk⟩ := σ.surjective (branch182 v (Erdos366.SplitDigits.incl v) g)
  have hm := orderFin198 d v u a j g
  rw [← ha] at hm
  have hp : 0 < ((v.resPrime.val:ℝ)) := by exact_mod_cast v.resPrime.property.pos
  refine ⟨((a,j),k),Prod.ext ha (hg.trans hk.symm),hi.trans_eq hm,hq.trans hm,?_⟩
  funext l
  exact (hr (.inl l)).trans (originEntry198 d v σ _ (mul_pos (zpow_pos hp _) hu') a j g k hk.symm hi l)

theorem backward198 (j : Row198 n (Module.finrank ℚ E)) (hj : 0 < (orders198 v.resPrime u n (Module.finrank ℚ E)) j) :
    ∃ i : ({i : Occ (listData182 d b v (Erdos366.SplitDigits.incl v)) u // blockAt (listData182 d b v (Erdos366.SplitDigits.incl v)) u i = (rank182 d none).val}), placeAt (listData182 d b v (Erdos366.SplitDigits.incl v)) u i.val = slots198 σ n j ∧
      Erdos366.Leading.orderAt (listData182 d b v (Erdos366.SplitDigits.incl v)) u i.val = (orders198 v.resPrime u n (Module.finrank ℚ E)) j ∧ ((fun i : ({i : Occ (listData182 d b v (Erdos366.SplitDigits.incl v)) u // blockAt (listData182 d b v (Erdos366.SplitDigits.incl v)) u i = (rank182 d none).val}) => fun j : Fin (n+1) => rowAt (listData182 d b v (Erdos366.SplitDigits.incl v)) u i.val (b.yOrd (.inl j)))) i = (onBranches198 n (original198 ((Subtype.mk v rfl : PPlace E v.resPrime.val)) σ x y d.form.c d.form.d)) j := by
  have hu' := one_pos.trans_le hu.1
  rcases j with ⟨⟨a,j⟩,k⟩
  obtain ⟨g,hg⟩ := (atBranch (p := v.resPrime) ((Subtype.mk v rfl : PPlace E v.resPrime.val))).surjective (σ k)
  have hh := (branchAt198 v g).trans hg
  have hm := orderFin198 d v u a j g
  have hi : 0 < finalOrders d.scalar n g (((v.resPrime.val:ℝ))^(a.val:ℤ)*u) (.inl j) := by
    rw [hm]; exact hj
  obtain ⟨i,hs,hc,hq,hr⟩ := occExists198 d b v.resPrime ((Subtype.mk v rfl : PPlace E v.resPrime.val)) hu' (a.val:ℤ) g (.inl j) hi
  have hp : 0 < ((v.resPrime.val:ℝ)) := by exact_mod_cast v.resPrime.property.pos
  refine ⟨⟨i,hc⟩,hs.trans (Prod.ext rfl hh),hq.trans hm,?_⟩
  funext l
  exact (hr (.inl l)).trans (originEntry198 d v σ _ (mul_pos (zpow_pos hp _) hu') a j g k hh hi l)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.orderFin198
#print axioms Erdos366.Skeleton.Neutral.originEntry198
#print axioms Erdos366.Skeleton.Neutral.forward198
#print axioms Erdos366.Skeleton.Neutral.backward198
