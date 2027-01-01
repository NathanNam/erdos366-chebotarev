import SK1663Offers
import SK1652End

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


set_option maxHeartbeats 690000
set_option maxRecDepth 14000
open Erdos366.BatchGate Erdos366.RingGate Finset
open OAI.NumberTheory.Beal.Profile
open scoped NumberField
omit [IsGalois ℚ E]
variable {K : Type} [Field K] [NumberField K] {v₀ : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v₀ κ) {Ω : Type} [Finite Ω] [Nonempty Ω] {D : Env Ω}
    {N : ℕ} {A : Type} [Fintype A] {v : FinPlace E}

theorem supplyRead1677 {r : Matrix (Fin N) A (rf186 v)} {gain : Fin N → ℝ}
    {ord : A ≃ Fin (Fintype.card A)} {last : {i // 0 < gain i} → A}
    {c : {i // 0 < gain i} → Fin N → rf186 v}
    (hs : supply1663 r gain ord last c) (G : ℕ) (X : A → Ω → 𝓞 E) (a : A)
    (base u : ℝ) (V : Read Z.series (fun _ => D))
    (hu : credit1663 gain last a / (G:ℝ)^2 ≤ u)
    (hm : credit1663 gain last a = 0 → Read.tap (up base) (fun _ => X a) ≤ V)
    (he : ∀ b, ord b < ord a → Read.tap (up (base+u)) (fun _ => X b) ≤ V)
    (hr : ∀ i, 0 < gain i → Read.tap (up (base + gain i / (G:ℝ)^2))
      (fun _ x => ∑ b, r i b * residueMap v (X b x)) ≤ V) :
    Read.tap (up (base + credit1663 gain last a / (G:ℝ)^2))
      (fun _ x => residueMap v (X a x)) ≤ V := by
  refine Read.le_iff.mpr fun W y hy => World.sees_tap.mpr ⟨hy.assigns,?_⟩
  by_cases ha : ∃ i, last i = a
  · obtain ⟨i,rfl⟩ := ha
    rw [pivotCredit1663 gain last hs.1 i] at hu ⊢
    let d := base + gain i.val / (G:ℝ)^2
    have rows : W.At (up d) (fun q t (j : {j // gain i.val ≤ gain j}) =>
        ∑ b, r j.val b * residueMap v (X b (y q t))) := by
      refine World.at_pi.mpr fun j => ?_
      refine (World.sees_tap.mp (hy.mono (hr j.val (i.property.trans_le j.property)))).2.cool ?_
      intro s
      rw [temp_up,temp_up]
      exact add_le_add_right (div_le_div_of_nonneg_right j.property (sq_nonneg _)) _
    have earlier : W.At (up d) (fun q t (b : {b // ord b < ord (last i)}) =>
        X b.val (y q t)) := by
      refine World.at_pi.mpr fun b => ?_
      refine (World.sees_tap.mp (hy.mono (he b.val b.property))).2.cool ?_
      intro s
      rw [temp_up,temp_up]
      exact add_le_add_right hu _
    refine (rows.pair earlier).of_factors (.of_forall fun q t t' h => ?_)
    have hrow := congrArg Prod.fst h
    have hearly := congrArg Prod.snd h
    have hp := (hs.2 i).2.2.2
    refine (hp (fun b => residueMap v (X b (y q t)))).symm.trans
      (Eq.trans ?_ (hp (fun b => residueMap v (X b (y q t')))))
    apply congrArg₂ (· - ·)
    · refine Finset.sum_congr rfl fun j hj => ?_
      exact congrArg (c i j * ·) (congrFun hrow ⟨j,(mem_filter.mp hj).2⟩)
    · refine Finset.sum_congr rfl fun b hb => ?_
      exact congrArg ((∑ j, c i j * r j b) * ·)
        (congrArg (residueMap v) (congrFun hearly ⟨b,(mem_filter.mp hb).2⟩))
  · have hz : credit1663 gain last a = 0 :=
      sum_eq_zero fun i _ => ite_eq_right fun he => ha ⟨i,he⟩
    rw [hz,zero_div,add_zero]
    exact (World.sees_tap.mp (hy.mono (hm hz))).2.map (fun _ => residueMap v)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.supplyRead1677
