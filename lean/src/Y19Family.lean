import Y19Cover
import Y19Stack

namespace Erdos366.Bands
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Diagonal Erdos366.Sep
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {Z : ScaledModel v κ} {l d m : ℕ}
    (I : Sector) {E : Type} [Field E] [NumberField E]
    {α : Type} {s : α → Set ℝ} (B : ∀ i, Frame Z (l+1) d (s i))
local notation "Y" => (fun _ => Fin m → ModO E (v.resPrime.val ^ (l+1)))

theorem joint_below (S : Finset α) (P : α → BProbe Z.series I Y)
    (hu : ∀ i, P i ≤ roof (B i) I E m)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (s i) (s j))
    (hi : Inside v.resPrime.val (⋃ i ∈ S, s i)) :
    (S.sup P).cap = ∑ i ∈ S, (P i).cap ∧
      (S.Nonempty → ∃ C : Frame Z (l+1) d (⋃ i ∈ S, s i), S.sup P ≤ roof C I E m) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hn ih =>
    have hs := Finset.subset_insert i S
    have h0 := Finset.mem_insert_self i S
    have he : (⋃ j ∈ insert i S, s j) = s i ∪ (⋃ j ∈ S, s j) := by simp
    rw [he] at hi
    have hi' : Inside v.resPrime.val (⋃ j ∈ S, s j) := by
      obtain ⟨D,hD,h⟩ := hi
      exact ⟨D, subset_union_right.trans hD,h⟩
    have hD : Disjoint (s i) (⋃ j ∈ S, s j) := by
      apply Set.disjoint_left.mpr
      intro r hr hr'
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hr'
      obtain ⟨hj',hrj⟩ := Set.mem_iUnion.mp hj
      exact Set.disjoint_left.mp (hd i h0 j (hs hj') (by rintro rfl; contradiction)) hr hrj
    obtain ⟨h₁,h₂⟩ := ih (fun a ha b hb => hd a (hs ha) b (hs hb)) hi'
    rw [Finset.sup_insert,Finset.sum_insert hn,he]
    by_cases hS : S.Nonempty
    · obtain ⟨C,hC⟩ := h₂ hS
      have hp : P i ⊓ S.sup P = ⊥ := le_bot_iff.mp
        ((inf_le_inf (hu i) hC).trans_eq (roof_disjoint (B i) C I E m hi hD))
      have h := BProbe.cap_modular (P i) (S.sup P)
      rw [hp,BProbe.cap_bot,add_zero,h₁] at h
      exact ⟨h,fun _ => ⟨union_frame (B i) C,(sup_le_sup (hu i) hC).trans_eq
        (roof_union (B i) C I E m)⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp only [Finset.sup_empty,sup_bot_eq,Finset.sum_empty,add_zero,Finset.notMem_empty,
        Set.iUnion_of_empty,Set.iUnion_empty,Set.union_empty]
      exact ⟨trivial,fun _ => ⟨B i,hu i⟩⟩

theorem bounded_add (S : Finset α) (b : Plane) (P : α → Probe Z.series I Y)
    (hl : ∀ i, Probe.tap b ≤ P i)
    (hu : ∀ i, P i ≤ (roof (B i) I E m).raw.shift b)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (s i) (s j))
    (hi : Inside v.resPrime.val (⋃ i ∈ S, s i)) :
    (stack b S P).cap b = ∑ i ∈ S, (P i).cap b := by
  choose Q hQ hP using fun i => lower_at b (P i) _ (hl i) (hu i)
  rw [show P = fun i => (Q i).raw.shift b from (funext hP).symm,
    stack_size,(joint_below I B S Q hQ hd hi).1,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Probe.cap,Probe.len_shift,add_sub_cancel_right,BProbe.scale_cap]

end
end Erdos366.Bands
