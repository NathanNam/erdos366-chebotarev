import SK182ListBatch
import Q18Defs

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory Erdos366 Erdos366.SourceLists
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (b : Stage d) (g : Gal(E/ℚ)) (u : ℝ)

/-- Relabel and permute the columns of the given independent slot basis. -/
theorem listLI182 (hu : 0 < u) :
    LinearIndependent E (coeffs (batch182 d b g u)) := by
  let h := liveEquiv182 d b g u
  let T : (Coord n S → E) →ₗ[E] (Fin (Fintype.card (Coord n S)) → E) :=
    { toFun := fun r j => r (b.yOrd.symm j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hin : Function.Injective T := by
    intro x y he
    funext j
    have hx : x (b.yOrd.symm (b.yOrd j)) = y (b.yOrd.symm (b.yOrd j)) := congrFun he (b.yOrd j)
    simpa using hx
  have h0 := (d.rows.basis g u hu 1 one_pos).independent_new.comp h h.injective
  convert h0.map' T (LinearMap.ker_eq_bot.mpr hin) using 1
  exact funext (listRow182 d b g u)

/-- At every positive level the active list spans the desired filtered space. -/
theorem listLevel182 (hp : padded d b) (hu : 0 < u) {k : ℕ} (hk : 0 < k) :
    Erdos366.Flag.level E (SourceLists.orders (batch182 d b g u)) k (coeffs (batch182 d b g u)) =
      pureLayer d b.rows b.yOrd g u k := by
  rw [← stageRow_span d b hp g hu hk]
  unfold Erdos366.Flag.level
  congr 1
  ext x
  constructor
  · rintro ⟨⟨j,hj⟩,rfl⟩
    rw [listOrder182] at hj
    exact ⟨⟨(liveEquiv182 d b g u j).val,hj⟩,(listRow182 d b g u j).symm⟩
  · rintro ⟨j,rfl⟩
    let j' : Live d g u 1 := ⟨j.val,hk.trans_le j.property⟩
    let i := (liveEquiv182 d b g u).symm j'
    have hi : liveEquiv182 d b g u i = j' := Equiv.apply_symm_apply _ j'
    refine ⟨⟨i,by rw [listOrder182,hi]; exact j.property⟩,?_⟩
    change coeffs (batch182 d b g u) i = _
    rw [listRow182,hi]
    rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.listLI182
#print axioms Erdos366.Skeleton.Neutral.listLevel182
