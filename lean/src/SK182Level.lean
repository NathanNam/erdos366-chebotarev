import SK182Original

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


open Erdos366.Cells Erdos366.GraphLift Erdos366.SourceLists OAI.NumberTheory.Beal.Jets
variable (b : Stage d) (v : FinPlace E) (e : E →+* ℂ_[v.resPrime]) (g : Gal(E/ℚ)) {u : ℝ}

abbrev oldVec182 (u : ℝ) := before (tag (v := v) e (tileG182 d)) (tileQ182 d)
  (tilePos182 d b) (graphRows182 d b) (tileFamily178 d v.resPrime) u (branch182 v e g)

theorem before182 (j : slot182 d v e g u) (k : Fin (Fintype.card (Coord n S))) :
    oldVec182 d b v e g u j k = (b.rows (.inl j.val.1) (b.yOrd.symm k) : E) := by
  simp only [oldVec182,before,graphRows182,tilePos182,Equiv.symm_apply_apply]

theorem independentOld182 (hb : padded d b) (hu : 0 < u) :
    LinearIndependent E (oldVec182 d b v e g u) := by
  let h := old182 d v e g hu
  let T : (Coord n S → E) →ₗ[E] (Fin (Fintype.card (Coord n S)) → E) :=
    { toFun := fun r j => r (b.yOrd.symm j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hin : Function.Injective T := by
    intro x y h
    funext j
    have he : x (b.yOrd.symm (b.yOrd j)) = y (b.yOrd.symm (b.yOrd j)) := congrFun h (b.yOrd j)
    simpa using he
  have h0 := (d.rows.basis g u hu 1 one_pos).independent.comp h h.injective
  have h1 := h0.map' T (LinearMap.ker_eq_bot.mpr hin)
  let c := fun j : slot182 d v e g u => Units.mk0 (b.a j.val.1) (hb.1 j.val.1).1
  convert h1.units_smul c using 1
  funext j k
  rw [before182]
  exact (hb.1 j.val.1).2 (b.yOrd.symm k)

theorem levelOld182 (hu : 0 < u) {k : ℕ} (hk : 0 < k) :
    Erdos366.Flag.level E (fun j : slot182 d v e g u => tileQ182 d j.val) k
      (oldVec182 d b v e g u) = pureLayer d b.rows b.yOrd g u k := by
  unfold Erdos366.Flag.level pureLayer
  congr 1
  ext row
  constructor
  · rintro ⟨⟨j,hj⟩,rfl⟩
    exact ⟨j.val.1,by rw [countAt182 d v e g j];exact hj,funext (before182 d b v e g j)⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨j,hj⟩ := oldSurj182 d v e g hu ⟨i.val,hk.trans_le hi⟩
    have he : j.val.1 = i := Subtype.ext (congrArg (fun a : {x : P // 1 ≤ counts d.marked x g u} => a.val) hj)
    subst i
    rw [countAt182 d v e g j] at hi
    exact ⟨⟨j,hi⟩,funext (before182 d b v e g j)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldVec182
#print axioms Erdos366.Skeleton.Neutral.before182
#print axioms Erdos366.Skeleton.Neutral.independentOld182
#print axioms Erdos366.Skeleton.Neutral.levelOld182
