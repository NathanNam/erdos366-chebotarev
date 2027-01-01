import CarryEnergy

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {G : Type} {H : Mesh}

abbrev Prof (K : Type) [Field K] [NumberField K] := Profile (Aut K)
variable {a b c : Prof K}

/-- The pairing is determined by the arithmetic energy on the very same mesh. -/
def pol (H : Mesh) (a b : Prof K) : ℝ :=
  (H.value (a+b) - H.value a - H.value b) / 2

theorem pol_same (ha : H.Step a) : pol H a a = H.value a := by
  unfold pol
  rw [(energy_quad H).twice a ha]
  ring

theorem pol_comm (H : Mesh) (a b : Prof K) : pol H a b = pol H b a := by
  unfold pol
  rw [add_comm a b]
  ring

theorem pol_add (ha : H.Step a) (hb : H.Step b) (hc : H.Step c) :
    pol H (a+b) c = pol H a c + pol H b c := by
  unfold pol
  linarith only [(energy_quad H).triple a b c ha hb hc]

theorem val_zero (H : Mesh) : H.value (0 : Prof K) = 0 := by
  have h := (energy_quad H).twice (0 : Prof K) (stepNil H)
  rw [zero_add] at h
  linarith only [h]

theorem pol_zero (H : Mesh) (c : Prof K) : pol H 0 c = 0 := by
  simp only [pol,zero_add,val_zero,sub_zero,sub_self,zero_div]

theorem pol_sum {I : Type} (s : Finset I) (f : I → Prof K) (hs : ∀ i, H.Step (f i))
    (hc : H.Step c) :
    H.Step (∑ i ∈ s, f i) ∧ pol H (∑ i ∈ s, f i) c = ∑ i ∈ s, pol H (f i) c := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, stepNil,pol_zero,and_self]
  | @insert i s hn ih =>
    rw [sum_insert hn,sum_insert hn,pol_add (hs i) ih.1 hc, ih.2]
    exact ⟨stepPlus (hs i) ih.1,rfl⟩

theorem pol_multiple (n : ℕ) (ha : H.Step a) (hc : H.Step c) :
    H.Step (n • a) ∧ pol H (n • a) c = n * pol H a c := by
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    pol_sum univ (fun _ : Fin n => a) (fun _ => ha) hc

theorem val_multiple (n : ℕ) (ha : H.Step a) :
    H.value (n • a) = (n:ℝ)^2 * H.value a := by
  obtain ⟨hs,hp⟩ := pol_multiple n ha ha
  rw [← pol_same hs,(pol_multiple n ha hs).2,pol_comm H a,hp,pol_same ha]
  ring

theorem val_sum {I : Type} [Fintype I] (f : I → Prof K) (hs : ∀ i, H.Step (f i)) :
    H.value (∑ i, f i) = ∑ i, ∑ j, pol H (f j) (f i) := by
  have h := (pol_sum univ f hs (stepNil H)).1
  rw [← pol_same h,(pol_sum univ f hs h).2]
  apply sum_congr rfl
  intro i _
  rw [pol_comm,(pol_sum univ f hs (hs i)).2]

theorem val_join {I : Type} [Fintype I] (n : ℕ) (ha : H.Step a)
    (f : I → Prof K) (hs : ∀ i, H.Step (f i)) :
    H.value (n • a + ∑ i, f i) =
      (n:ℝ)^2 * H.value a + (∑ i, ∑ j, pol H (f j) (f i)) +
      2 * n * (∑ i, pol H (f i) a) := by
  have h := (pol_sum univ f hs ha)
  have hp : pol H (n • a) (∑ i, f i) = n * (∑ i, pol H (f i) a) := by
    rw [(pol_multiple n ha h.1).2,pol_comm,h.2]
  rw [← val_multiple n ha,← val_sum f hs]
  rw [pol] at hp
  linarith only [hp]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms pol_add
#print axioms pol_sum
#print axioms val_multiple
#print axioms val_join
