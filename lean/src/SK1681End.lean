import SK1557End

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


open Global366.GainLink.Packet
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

theorem scale1681 (s : Alphabet d → ℝ) (i : Fin (Count d))
    (hs : 0 < s (reserveOrder187 d i)) (σ : E →+* ℂ) :
    localDepth1557 (reserveRows187 d) s i σ = Real.log (s (reserveOrder187 d i)) := by
  let e := reserveOrder187 d
  let a := arr186 (reserveRows187 d) s σ.toRatAlgHom
  let V := Submodule.span ℂ {z : EuclideanSpace ℂ (Alphabet d) | ∃ j, j < i ∧ z = a j}
  unfold localDepth1557
  rw [← logResidual]
  refine congrArg Real.log ?_
  change Metric.infDist (a i) (V : Set (EuclideanSpace ℂ (Alphabet d))) = s (e i)
  have coord (j : Fin (Count d)) (c : Alphabet d) :
      a j c = if e j = c then (s c:ℂ) else 0 := by
    change σ.toRatAlgHom (reserveRows187 d j c : E) * (s c:ℂ) = _
    simp only [reserveRows187,Matrix.of_apply,e]
    split <;> simp
  have norm : ‖a i‖ = s (e i) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hs.le,EuclideanSpace.norm_sq_eq,
      Finset.sum_eq_single_of_mem (e i) (Finset.mem_univ _)]
    · simp [coord,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      rfl
    · intro c _ hc
      simp [coord,hc.symm]
  refine le_antisymm ?_ ((Metric.le_infDist ⟨0,V.zero_mem⟩).mpr ?_)
  · apply (Metric.infDist_le_dist_of_mem (show (0 : EuclideanSpace ℂ (Alphabet d)) ∈
        (V : Set (EuclideanSpace ℂ (Alphabet d))) from V.zero_mem)).trans
    rw [dist_zero_right,norm]
  · intro z hz
    have van : z (e i) = 0 := by
      change z ∈ Submodule.span ℂ {w : EuclideanSpace ℂ (Alphabet d) | ∃ j, j < i ∧ w = a j} at hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j,hj,rfl⟩ := hy
        rw [coord,ite_eq_right (e.injective.ne hj.ne)]
      | zero => rfl
      | add x y _ _ hx hy => simp [hx,hy]
      | smul c x _ hx => simp [hx]
    rw [dist_eq_norm]
    refine le_trans ?_ (PiLp.norm_apply_le _ (e i))
    simp [van,coord,Complex.norm_real,Real.norm_eq_abs,le_abs_self]

theorem localReserve1681 (p₀ : ℕ → ℕ) (G : ℕ) (x : Alphabet d) (σ : E →+* ℂ) :
    localDepth1557 (reserveRows187 d) (factors (0 : Padded d → ℝ) (reserveDepth d p₀ G))
      ((reserveOrder187 d).symm x) σ = if x ∈ zone1497 d then -reserveDepth d p₀ G else 0 := by
  have h := oneScale1557 d (reserveDepth d p₀ G) 0 x
  rw [scale1681 d _ _ _ σ,Equiv.apply_symm_apply,h.2]
  · have hz : Sum.elim (0 : Padded d → ℝ) (fun _ => 0) x = 0 := by cases x <;> rfl
    rw [hz,add_zero]
  · rw [Equiv.apply_symm_apply]; exact h.1

theorem reserve1681 (p₀ : ℕ → ℕ) (G : ℕ) (x : Alphabet d) :
    gamma (reserveRows187 d) (factors (0 : Padded d → ℝ) (reserveDepth d p₀ G))
      (· < ·) ((reserveOrder187 d).symm x) = untouched1493 (G:=G) d p₀ x := by
  have card : Fintype.card (E →+* ℂ) = Module.finrank ℚ E :=
    (Fintype.card_congr (RingHom.equivRatAlgHom E ℂ)).trans (AlgHom.card ℚ E ℂ)
  rw [← totalLocal1557]
  simp only [localReserve1681,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul]
  rcases x with u|v|w
  · have h : Sum.inl u ∉ zone1497 d := by
      intro ht
      obtain ⟨k,_,eq⟩ := Finset.mem_map.mp ht
      change Sum.inr (Sum.inr k) = (Sum.inl u : Alphabet d) at eq
      cases eq
    simp [h,untouched1493]
  · have h : Sum.inr (Sum.inl v) ∉ zone1497 d := by
      intro ht
      obtain ⟨k,_,eq⟩ := Finset.mem_map.mp ht
      change Sum.inr (Sum.inr k) = (Sum.inr (Sum.inl v) : Alphabet d) at eq
      cases eq
    simp [h,untouched1493]
  · have h : Sum.inr (Sum.inr w) ∈ zone1497 d :=
      Finset.mem_map.mpr ⟨w,Finset.mem_univ _,rfl⟩
    simp [h,untouched1493]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scale1681
#print axioms Erdos366.Skeleton.Neutral.localReserve1681
#print axioms Erdos366.Skeleton.Neutral.reserve1681
