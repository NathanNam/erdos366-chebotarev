import SK182DetLinear
import SK182DetLift
import SK182DetScales
import SK158Layer

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet
open Global366.RealLocal Erdos366.SourceLists
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8900

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (b : Stage d)

section
variable {F : Type} [NormedField F] (ρ : E →+* F)
variable {J : Type} [Fintype J] [DecidableEq J] (q : J → ℕ)
  (r s : J → Fin (Fintype.card (Coord n S)) → E)

/-- Compare a single active level in the graph calculation to the
original row basis, undoing the integral padding and column order. -/
theorem detLevel182 (hp : padded d b) (g : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u)
    {k : ℕ} (hk : 0 < k)
    (α : Flag.Active q k ≃ {i // k ≤ counts d.marked i g u})
    (β : Flag.Active q k ≃ Live d g u k)
    (hr : ∀ (j : Flag.Active q k) i, r j.val i = (b.rows
       (.inl ⟨(α j).val, level_positive d g hu hk _ (α j).property⟩) (b.yOrd.symm i) : E))
    (hs : ∀ j : Flag.Active q k, s j.val = stageRow d b g u k (β j))
    (hm : Flag.level E q k r = Flag.level E q k s) :
    ‖ρ (Flag.change E q k r s).det‖ =
      ‖ρ (d.rows.levelDet g u k / ∏ i : {i // k ≤ counts d.marked i g u},
        detScale182 d b i.val)‖ := by
  rw [RowSystem.levelDet, dite_eq_left hu, dite_eq_left hk]
  refine detNorm182 ρ (d.rows.basis g u hu k hk) α β
    (fun i => detScale182 d b i.val) (fun i => detScaleNe182 d b hp i.val) _ ?_
  intro j
  have h := Flag.change_spec q k r s hm j
  rw [hs] at h
  funext i
  have he := congrFun h (b.yOrd i)
  simp only [stageRow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Equiv.symm_apply_apply, hr] at he
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Eq.trans (Finset.sum_congr rfl fun j' _ => ?_) he
  have hi := level_positive d g hu hk _ (α j').property
  rw [detScale182,dite_eq_left hi]
  exact congrArg (_ * ·) ((hp.1 ⟨_,hi⟩).2 i).symm

end

section
variable {F : Type} [NormedField F] (ρ : E →+* F)
variable {J : Type} [Fintype J] [DecidableEq J] (q : J → ℕ)
  (r s : J → Fin (Fintype.card (Coord n S)) → E)

/-- Equality of the entire determinant norms under any matching
preserving the order of each row. Only the active rows are needed. -/
theorem detFull182 (hp : padded d b) (g : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u)
    (α : J ≃ {i // 1 ≤ counts d.marked i g u}) (β : J ≃ Live d g u 1)
    (hα : ∀ j, counts d.marked (α j).val g u = q j)
    (hβ : ∀ j, finalOrders d.scalar n g u (β j).val = q j)
    (hr : ∀ j i, r j i = (b.rows
       (.inl ⟨(α j).val, level_positive d g hu one_pos _ (α j).property⟩) (b.yOrd.symm i) : E))
    (hs : ∀ j, s j = stageRow d b g u 1 (β j))
    (hm : ∀ k, 0 < k → Flag.level E q k r = Flag.level E q k s) :
    ‖ρ (Flag.multDet E q r s)‖ = ‖ρ (transformedDet d b g u)‖ := by
  let R := fun i => counts d.marked i g u
  rw [Flag.multDet, detSup182 q R α hα,transformedDet,RowSystem.multDet,
    ← detScaleProd182 d b R, ← Finset.prod_div_distrib, map_prod, map_prod,
    norm_prod,norm_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  exact detLevel182 d b ρ q r s hp g hu (Nat.succ_pos k)
    (detLift182 q R α hα (Nat.succ_pos k))
    (detLift182 q (finalOrders d.scalar n g u) β hβ (Nat.succ_pos k))
    (fun j i => hr j.val i) (fun j => hs j.val) (hm _ (Nat.succ_pos k))

end

section
variable {F : Type} [NormedField F] (ρ : E →+* F)
variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] (q : J → ℕ)
  (r : J → Fin (Fintype.card (Coord n S)) → E) (z : K → ℕ)
  (s : K → Fin (Fintype.card (Coord n S)) → E)

/-- The existential alignment in the original determinant can be chosen
independently of every level basis. The two input embeddings below
encode the lists by the actual active rows. -/
theorem detListed182 (hp : padded d b) (g : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u)
    (α : J ≃ {i // 1 ≤ counts d.marked i g u}) (β : K ≃ Live d g u 1)
    (hα : ∀ j, counts d.marked (α j).val g u = q j)
    (hβ : ∀ j, finalOrders d.scalar n g u (β j).val = z j)
    (hr : ∀ j i, r j i = (b.rows
       (.inl ⟨(α j).val, level_positive d g hu one_pos _ (α j).property⟩) (b.yOrd.symm i) : E))
    (hs : ∀ j, s j = stageRow d b g u 1 (β j))
    (hi : LinearIndependent E r) (hj : LinearIndependent E s)
    (hm : ∀ k, 0 < k → Flag.level E q k r = Flag.level E z k s) :
    ‖ρ (Leading.listed q r z s)‖ = ‖ρ (transformedDet d b g u)‖ := by
  have hq (j : J) : 0 < q j := by rw [← hα]; exact (α j).property
  have hz (j : K) : 0 < z j := by rw [← hβ]; exact (β j).property
  obtain ⟨f,hf,_⟩ := Flag.match_levels q z r s hq hz hi hj hm
  have h : ∃ e : J ≃ K, ∀ j, z (e j) = q j := ⟨f,hf⟩
  have hv := Flag.align_levels q z r s hq hz hi hj hm h.choose h.choose_spec
  rw [Leading.listed, dite_eq_left h]
  exact detFull182 d b ρ q r (s ∘ h.choose) hp g hu α (h.choose.trans β)
    hα (fun j => (hβ _).trans (h.choose_spec j)) hr
    (fun j => hs _) (fun k _ => hv.2.2 k)

end

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.detLevel182
#print axioms Erdos366.Skeleton.Neutral.detFull182
#print axioms Erdos366.Skeleton.Neutral.detListed182
