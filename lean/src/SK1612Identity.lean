import SK1603End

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
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

section
variable (K C : Type) [Field K] [NumberField K] [Fintype C] [DecidableEq C]

def identity1612 : Matrix (Fin (Fintype.card C)) C (𝓞 K) :=
  (1 : Matrix C C (𝓞 K)).submatrix (Fintype.equivFin C).symm id

omit [NumberField K] in
theorem row1612 (c : C) : identity1612 K C (Fintype.equivFin C c) = (1 : Matrix C C (𝓞 K)) c := by
  change (1 : Matrix C C (𝓞 K)) ((Fintype.equivFin C).symm (Fintype.equivFin C c)) = _
  rw [Equiv.symm_apply_apply]

omit [NumberField K] in
theorem bijective1612 : Function.Bijective (identity1612 K C).mulVec := by
  let e := Fintype.equivFin C
  have he (x : C → 𝓞 K) : (identity1612 K C).mulVec x = x ∘ e.symm := by
    change (1 : Matrix C C (𝓞 K)).mulVec x ∘ e.symm = _
    rw [Matrix.one_mulVec]
  constructor
  · intro x y h
    rw [he,he] at h
    funext c
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun h (e c)
  · intro y
    exact ⟨y ∘ e, by rw [he]; funext i; simp⟩

theorem entries1612 {B : ℝ} (hB : 1 ≤ B) : boundedEntries (identity1612 K C) B := by
  intro i j σ
  simp only [identity1612,Matrix.submatrix_apply,id_eq,Matrix.one_apply]
  split
  · simpa using hB
  · simpa using (zero_le_one.trans hB)

omit [NumberField K] in
theorem discount1612 (D : Mesh) (m : ℕ) (I : Type) [Fintype I]
    (i : Fin (Fintype.card C)) :
    discount212 D m (fun _ : C => (0 : Profile I)) (identity1612 K C) i = 0 := by
  unfold discount212
  refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun l _ => ?_
  dsimp only
  refine Finset.sum_eq_zero fun a _ => ite_eq_right ?_
  intro hm
  obtain ⟨z,hz,hn,_⟩ := (Finset.mem_filter.mp hm).2
  obtain ⟨c,hc⟩ := used185 _ _ hz (fun he => hn (congrFun he i))
  exact Nat.not_succ_le_zero a.val hc.1

end

omit [IsGalois ℚ E]
variable {C : Type} [Fintype C] [DecidableEq C] (u : Readings E C G)
    (sys : WindowPrice.System E) (pr : Finset Nat.Primes)

theorem increment1612 (l : ℕ) (k : C → ℝ) :
    increment u sys pr l (identity1612 E C) (k ∘ (Fintype.equivFin C).symm) =
      increment u sys pr l (1 : Matrix C C (𝓞 E)) k := by
  have he : extension u (identity1612 E C) (k ∘ (Fintype.equivFin C).symm) =
      extension u (1 : Matrix C C (𝓞 E)) k := by
    unfold extension
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← (Fintype.equivFin C).sum_comp]
    simp only [Function.comp_apply,Equiv.symm_apply_apply,row1612]
  unfold increment
  rw [he]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.identity1612
#print axioms Erdos366.Skeleton.Neutral.row1612
#print axioms Erdos366.Skeleton.Neutral.bijective1612
#print axioms Erdos366.Skeleton.Neutral.entries1612
#print axioms Erdos366.Skeleton.Neutral.discount1612
#print axioms Erdos366.Skeleton.Neutral.increment1612
