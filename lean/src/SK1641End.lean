import SK1636End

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


open scoped BigOperators

variable {ι : Type} {u : Ultrafilter ι} {Λ : Series u}
  {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
  {A : ∀ i, Env (X i)} {J : Type} [DecidableEq J]
theorem mean1641 (F : Finset J → Read Λ A) (s : Finset J) (hs : s.Nonempty)
    (h : ∀ t ⊆ s, t.Nonempty → ∀ j ∈ s, j ∉ t →
      Read.Interp ((t.card:ℝ)+1)⁻¹ (F t) (F {j}) (F (insert j t))) :
    (F s).cost ≤ (s.card:ℝ)⁻¹ • ∑ j ∈ s, (F {j}).cost := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert j t hj ih =>
    by_cases ht : t.Nonempty
    · have hs' := Finset.subset_insert j t
      have step := h t hs' ht j (Finset.mem_insert_self _ _) hj
      have hm := ih ht (fun r hr he k hk hkr => h r (hr.trans hs') he k (hs' hk) hkr)
      have hp : 0 < (t.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ht
      have hθ : ((t.card:ℝ)+1)⁻¹ ∈ Set.Icc (0:ℝ) 1 :=
        ⟨by positivity,inv_le_one_of_one_le₀ (by linarith only [hp])⟩
      have weight : (1-((t.card:ℝ)+1)⁻¹) * (t.card:ℝ)⁻¹ = ((t.card:ℝ)+1)⁻¹ := by
        field_simp
        ring
      refine (step.cost hθ).trans ((add_le_add
        (smul_le_smul_of_nonneg_left hm (sub_nonneg.mpr hθ.2)) le_rfl).trans_eq ?_)
      rw [smul_smul,weight,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,
        Finset.sum_insert hj,smul_add,add_comm]
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      simp

theorem gain1641 (B : Read Λ A) (F : Finset J → Read Λ A) (s : Finset J) (hs : s.Nonempty)
    (h : ∀ t ⊆ s, t.Nonempty → ∀ j ∈ s, j ∉ t →
      Read.Interp ((t.card:ℝ)+1)⁻¹ (F t) (F {j}) (F (insert j t))) :
    (B ⊔ F s).cost - B.cost ≤ (s.card:ℝ)⁻¹ • ∑ j ∈ s, ((B ⊔ F {j}).cost - B.cost) := by
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hm := mean1641 (fun t => B ⊔ F t) s hs (fun t ht he j hj hn =>
    (Read.interp_refl _ _).sup (h t ht he j hj hn))
  rw [Finset.sum_sub_distrib,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,
    smul_sub,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
  exact sub_le_sub hm le_rfl

def weights1641 (s : Finset J) (j : J) : ℝ :=
  if j ∈ s then (s.card:ℝ)⁻¹ else 0
theorem combine1641 (s : Finset J) (hs : s.Nonempty) (j : J) (hj : j ∉ s) :
    let θ : ℝ := ((s.card:ℝ)+1)⁻¹
    weights1641 (insert j s) = (1-θ) • weights1641 s + θ • weights1641 {j} := by
  intro θ
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  funext k
  simp only [weights1641,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mem_insert,
    Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,Finset.card_singleton,
    Finset.mem_singleton,θ]
  by_cases hk : k = j
  · subst k
    simp [hj]
  · by_cases hks : k ∈ s
    · simp only [hk,hks,false_or,ite_true,ite_false,mul_zero,add_zero]
      field_simp
      ring
    · simp [hk,hks]

theorem jensen1641 [Fintype J] [Nonempty J] (F : (J → ℝ) → Read Λ A)
    (h : ∀ t : Finset J, t.Nonempty → ∀ j, j ∉ t →
      let θ : ℝ := ((t.card:ℝ)+1)⁻¹
      Read.Interp θ (F (weights1641 t)) (F (weights1641 {j}))
        (F ((1-θ) • weights1641 t + θ • weights1641 {j}))) :
    (F (fun _ => (Fintype.card J : ℝ)⁻¹)).cost ≤
      (Fintype.card J : ℝ)⁻¹ • ∑ j, (F (weights1641 {j})).cost := by
  have w : weights1641 (Finset.univ : Finset J) = fun _ => (Fintype.card J : ℝ)⁻¹ :=
    funext fun j => by simp [weights1641]
  have hm := mean1641 (fun t => F (weights1641 t)) Finset.univ Finset.univ_nonempty
    (fun t _ ht j _ hj => by
      rw [combine1641 t ht j hj]
      exact h t ht j hj)
  rw [w,Finset.card_univ] at hm
  exact hm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mean1641
#print axioms Erdos366.Skeleton.Neutral.gain1641
#print axioms Erdos366.Skeleton.Neutral.weights1641
#print axioms Erdos366.Skeleton.Neutral.combine1641
#print axioms Erdos366.Skeleton.Neutral.jensen1641
