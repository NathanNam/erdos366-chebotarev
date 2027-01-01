import SK1641End
import H68Source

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
open Erdos366.Raise
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
  {D : Z.ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
  {A : ∀ i, Env (D i)} {J K : Type} [DecidableEq J]
  (B : Read Z.series A) (V : Finset K) (owner : K → J)
  (R : K → ℝ → Read Z.series A) (δ : K → ℝ)

omit [IsGalois ℚ E] in
theorem owned1651 (hzero : ∀ k ∈ V, R k 0 ≤ B) (j : J) :
    B ⊔ V.sup (fun k => R k (weights1641 {j} (owner k) * δ k)) =
      B ⊔ (V.filter (fun k => owner k = j)).sup (fun k => R k (δ k)) := by
  have own (k : K) (hk : owner k = j) : weights1641 {j} (owner k) * δ k = δ k := by
    simp [weights1641,hk]
  refine le_antisymm (sup_le le_sup_left (Finset.sup_le ?_))
    (sup_le le_sup_left (Finset.sup_le ?_))
  · intro k hk
    by_cases hkj : owner k = j
    · rw [own k hkj]
      exact (Finset.le_sup (f := fun k => R k (δ k))
        (Finset.mem_filter.mpr ⟨hk,hkj⟩)).trans le_sup_right
    · have hz : weights1641 {j} (owner k) * δ k = 0 := by simp [weights1641,hkj]
      rw [hz]
      exact (hzero k hk).trans le_sup_left
  · intro k hk
    obtain ⟨hm,hkj⟩ := Finset.mem_filter.mp hk
    have hh := Finset.le_sup (f := fun r => R r (weights1641 {j} (owner r) * δ r)) hm
    rw [own k hkj] at hh
    exact hh.trans le_sup_right

omit [IsGalois ℚ E] in
theorem blend1651 (t : Finset J) (ht : t.Nonempty) (j : J) (hj : j ∉ t)
    (h : ∀ k ∈ V,
      let θ : ℝ := ((t.card:ℝ)+1)⁻¹
      let a := weights1641 t (owner k) * δ k
      let b := weights1641 {j} (owner k) * δ k
      Segment Z θ (R k a) (R k b) (R k (Erdos366.Raise.mix θ a b))) :
    Read.Interp ((t.card:ℝ)+1)⁻¹
      (V.sup (fun k => R k (weights1641 t (owner k) * δ k)))
      (V.sup (fun k => R k (weights1641 {j} (owner k) * δ k)))
      (V.sup (fun k => R k (weights1641 (insert j t) (owner k) * δ k))) := by
  let θ : ℝ := ((t.card:ℝ)+1)⁻¹
  let a := fun k => weights1641 t (owner k) * δ k
  let b := fun k => weights1641 {j} (owner k) * δ k
  have hθ : θ ∈ Set.Icc (0:ℝ) 1 := by
    unfold θ
    exact ⟨by positivity,inv_le_one_of_one_le₀ (by simp)⟩
  have hx (k : K) : weights1641 (insert j t) (owner k) * δ k =
      Erdos366.Raise.mix θ (a k) (b k) := by
    rw [combine1641 t ht j hj]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,θ,a,b,Erdos366.Raise.mix,add_mul,mul_assoc]
  have hh := (joint_rectangles (Z:=Z) (U:=V)
    (R₀:=fun k => R k (a k)) (R₁:=fun k => R k (b k))
    (Rm:=fun k => R k (Erdos366.Raise.mix θ (a k) (b k)))
    ⊥ hθ h).1
  simp only [bot_sup_eq] at hh
  simp only [hx]
  exact hh

variable [Fintype J] [Nonempty J]

omit [IsGalois ℚ E] in
theorem average1651 (hzero : ∀ k ∈ V, R k 0 ≤ B)
    (h : ∀ t : Finset J, t.Nonempty → ∀ j ∉ t, ∀ k ∈ V,
      let θ : ℝ := ((t.card:ℝ)+1)⁻¹
      let a := weights1641 t (owner k) * δ k
      let b := weights1641 {j} (owner k) * δ k
      Segment Z θ (R k a) (R k b) (R k (Erdos366.Raise.mix θ a b))) :
    (B ⊔ V.sup (fun k => R k (δ k / (Fintype.card J:ℝ)))).cost - B.cost ≤
      (Fintype.card J:ℝ)⁻¹ • ∑ j : J,
        ((B ⊔ (V.filter (fun k => owner k = j)).sup (fun k => R k (δ k))).cost - B.cost) := by
  let F := fun t : Finset J => V.sup (fun k => R k (weights1641 t (owner k) * δ k))
  have hm := gain1641 B F Finset.univ Finset.univ_nonempty (fun t _ ht j _ hj =>
    blend1651 Z V owner R δ t ht j hj (h t ht j hj))
  have hw (k : K) : weights1641 Finset.univ (owner k) * δ k =
      δ k / (Fintype.card J : ℝ) := by
    simp [weights1641,div_eq_mul_inv,mul_comm]
  simpa only [F,hw,Finset.card_univ,owned1651 Z B V owner R δ hzero] using hm

omit [IsGalois ℚ E] in
theorem averagedList1651 [Fintype K] (hzero : ∀ k, R k 0 ≤ B)
    (h : ∀ k, ∀ θ ∈ Set.Icc (0:ℝ) 1, ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1,
      Segment Z θ (R k (a * δ k)) (R k (b * δ k))
        (R k (Erdos366.Raise.mix θ (a * δ k) (b * δ k)))) :
    (B ⊔ Finset.univ.sup (fun k => R k (δ k / (Fintype.card J:ℝ)))).cost - B.cost ≤
      (Fintype.card J:ℝ)⁻¹ • ∑ j : J,
        ((B ⊔ (Finset.univ.filter (fun k => owner k = j)).sup (fun k => R k (δ k))).cost - B.cost) := by
  have hw (s : Finset J) (j : J) : weights1641 s j ∈ Set.Icc (0:ℝ) 1 := by
    unfold weights1641
    split
    · next hj =>
      have hs : 1 ≤ (s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨j,hj⟩
      exact ⟨by positivity,inv_le_one_of_one_le₀ hs⟩
    exact ⟨le_rfl,zero_le_one⟩
  refine average1651 Z B Finset.univ owner R δ (fun k _ => hzero k) ?_
  intro t _ j _ k _
  exact h k _ ⟨by positivity,inv_le_one_of_one_le₀ (by simp)⟩ _ (hw t _) _ (hw {j} _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.owned1651
#print axioms Erdos366.Skeleton.Neutral.blend1651
#print axioms Erdos366.Skeleton.Neutral.average1651
#print axioms Erdos366.Skeleton.Neutral.averagedList1651
