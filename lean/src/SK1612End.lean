import SK1612Identity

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
set_option maxHeartbeats 750000
set_option maxRecDepth 12000

theorem gamma1612 (K C : Type) [Field K] [NumberField K] [Fintype C] [DecidableEq C]
    (i : Fin (Fintype.card C)) : gamma (identity1612 K C) (fun _ => 1) (· < ·) i = 0 := by
  unfold gamma
  refine Finset.sum_eq_zero fun σ _ => ?_
  let e := (Fintype.equivFin C).symm
  let a : Fin (Fintype.card C) → EuclideanSpace ℂ C := fun j =>
    WithLp.toLp 2 (fun c => σ (identity1612 K C j c : K) * ((1 : ℝ) : ℂ))
  let V := Submodule.span ℂ {z : EuclideanSpace ℂ C | ∃ j, j < i ∧ z = a j}
  change Real.log (Metric.infDist (a i) (V : Set (EuclideanSpace ℂ C))) = 0
  have coord (j : Fin (Fintype.card C)) (c : C) :
      a j c = if e j = c then 1 else 0 := by
    change σ (identity1612 K C j c : K) * ((1 : ℝ) : ℂ) = _
    simp only [identity1612,Matrix.submatrix_apply,Matrix.one_apply,id_eq,e]
    split <;> simp
  have norm : ‖a i‖ = 1 := by
    rw [EuclideanSpace.norm_eq,Finset.sum_eq_single (e i)]
    · simp [coord]
    · intro c _ hc
      simp [coord,hc.symm]
    · simp
  suffices Metric.infDist (a i) (V : Set (EuclideanSpace ℂ C)) = 1 by
    rw [this,Real.log_one]
  refine le_antisymm ?_ ((Metric.le_infDist ⟨0,V.zero_mem⟩).mpr ?_)
  · apply (Metric.infDist_le_dist_of_mem (show (0 : EuclideanSpace ℂ C) ∈
        (V : Set (EuclideanSpace ℂ C)) from V.zero_mem)).trans
    rw [dist_zero_right,norm]
  · intro z hz
    have van : z (e i) = 0 := by
      change z ∈ Submodule.span ℂ {z : EuclideanSpace ℂ C | ∃ j, j < i ∧ z = a j} at hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j,hj,rfl⟩ := hy
        rw [coord,ite_eq_right (e.injective.ne hj.ne)]
      | zero => rfl
      | add x y _ _ hx hy => simp [hx,hy]
      | smul c x _ hx => simp [hx]
    rw [dist_eq_norm]
    refine le_trans ?_ (PiLp.norm_apply_le _ (e i))
    simp [van,coord]

omit [IsGalois ℚ E]
variable {C : Type} [Fintype C] [DecidableEq C] (u : Readings E C G)
    (sys : WindowPrice.System E) (pr : Finset Nat.Primes)

theorem blankCost1612 (D : Mesh) (m : ℕ) (I : Type) [Fintype I]
    {H cap ε : ℝ} (hH : 0 ≤ H) (hcap : H ≤ cap)
    (upper : ∀ M : Matrix (Fin (Fintype.card C)) C (𝓞 E), Function.Bijective M.mulVec →
      boundedEntries M (Real.exp ((G:ℝ)^4)) →
      ∀ h : Fin (Fintype.card C) → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
      (prefixMean G fun l => increment u sys pr l M h -
        ∑ i, h i * (fee u pr l + gamma M (fun _ => 1) (· < ·) i -
          discount212 D m (fun _ : C => (0 : Profile I)) M i)) ≤ ε) :
    (prefixMean G fun l => increment u sys pr l (1 : Matrix C C (𝓞 E)) (fun _ => H) -
      (Fintype.card C : ℝ) * H * fee u pr l) ≤ ε := by
  have hu := upper (identity1612 E C) (bijective1612 E C)
    (entries1612 E C (Real.one_le_exp (by positivity)))
    ((fun _ : C => H) ∘ (Fintype.equivFin C).symm) (fun _ _ _ => le_rfl)
    (fun _ => ⟨hH,hcap⟩)
  simpa only [increment1612,Function.comp_apply,gamma1612,discount1612,add_zero,sub_zero,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using hu

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gamma1612
#print axioms Erdos366.Skeleton.Neutral.blankCost1612
