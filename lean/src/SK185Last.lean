import SK185LastPick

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

open Erdos366.Skeleton.BasisUse Erdos366.BatchGate Erdos366.RingGate
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

open Finset Module

omit [NumberField E] in
/-- The whole subfamily at or above the least retained gain affords
as many last pivots as rows. Extend each coordinate vector by zero
outside this subfamily. -/
theorem lastLevel185 (r : Matrix (Fin N) A E) (gain : Fin N → ℝ)
    (ord : A ≃ Fin (Fintype.card A))
    (hi : LinearIndependent E (fun j a => r j a))
    (s : Finset (Fin N)) (i : Fin N) (_hi : i ∈ s)
    (hmin : ∀ j ∈ s, gain i ≤ gain j) :
    ∃ w : Finset A, s.card ≤ w.card ∧ ∀ a ∈ w, ∃ c : Fin N → E,
      (∀ j, gain j < gain i → c j = 0) ∧
      (∑ j, c j * r j a) ≠ 0 ∧
      ∀ b, ord a < ord b → (∑ j, c j * r j b) = 0 := by
  let u (j : ↥s) (a : Fin (Fintype.card A)) := r j.val (ord.symm a)
  have hu : LinearIndependent E u := by
    have hi' : LinearIndependent E (fun j : ↥s => fun a => r j.val a) :=
      hi.comp Subtype.val Subtype.val_injective
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    refine Fintype.linearIndependent_iff.mp hi' c ?_
    funext a
    have he := congrFun hc (ord a)
    simpa only [u,Finset.sum_apply,Pi.smul_apply,Equiv.symm_apply_apply,Pi.zero_apply] using he
  let V := Submodule.span E (Set.range u)
  refine ⟨(pivots V).map ord.symm.toEmbedding,?_,?_⟩
  · have h : (pivots V).card = finrank E V :=
      orderedRank179 V (fun j => OrderDual.toDual j) (fun _ _ he => he)
    rw [card_map,h,show finrank E V = Fintype.card ↥s from finrank_span_eq_card hu,
      Fintype.card_coe]
  · intro a ha
    obtain ⟨k,hk,rfl⟩ := mem_map.mp ha
    obtain ⟨v,hv,hn,hz⟩ := (mem_filter.mp hk).2
    obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun E (v := u)).mp hv
    let c (j : Fin N) := if hj : j ∈ s then d ⟨j,hj⟩ else 0
    have ho (a : A) : (∑ j, c j * r j a) = v (ord a) := by
      rw [← Finset.sum_subset (s.subset_univ) (f := fun j => c j * r j a) (by
        intro j _ hj
        simp [c,hj])]
      rw [Finset.sum_subtype s (p := fun j => j ∈ s) (fun _ => Iff.rfl)]
      have he := congrFun hd (ord a)
      have hcv (j : ↥s) : c j.val = d j := by unfold c; rw [dite_eq_left j.property]
      simpa only [u,Finset.sum_apply, Pi.smul_apply,smul_eq_mul, Equiv.symm_apply_apply,
        hcv] using he
    refine ⟨c,?_,?_,?_⟩
    · intro j hj
      unfold c
      rw [dite_eq_right (fun h => hj.not_ge (hmin j h))]
    · change (∑ j, c j * r j (ord.symm k)) ≠ 0
      rw [ho,ord.apply_symm_apply]
      exact hn
    · intro b hb
      change ord (ord.symm k) < ord b at hb
      rw [ord.apply_symm_apply] at hb
      exact (ho b).trans (hz _ hb)

omit [NumberField E] in
/-- Assign distinct last coordinates to exactly the positive-gain
readings, preserving availability at each reading's own gain. -/
theorem last185 (r : Matrix (Fin N) A E) (gain : Fin N → ℝ)
    (ord : A ≃ Fin (Fintype.card A)) (hi : LinearIndependent E (fun j a => r j a)) :
    let I := {i // 0 < gain i}
    ∃ last : I → A, Function.Injective last ∧ ∀ i, ∃ c : Fin N → E,
      (∀ j, gain j < gain i.val → c j = 0) ∧
      (∑ j, c j * r j (last i)) ≠ 0 ∧
      ∀ a, ord (last i) < ord a → (∑ j, c j * r j a) = 0 := by
  let s := univ.filter (fun i => 0 < gain i)
  obtain ⟨f,hf,h⟩ := pickLast185 gain (fun i a => ∃ c : Fin N → E,
    (∀ j, gain j < gain i → c j = 0) ∧ (∑ j, c j * r j a) ≠ 0 ∧
    ∀ b, ord a < ord b → (∑ j, c j * r j b) = 0) (lastLevel185 r gain ord hi) s
  let e : {i // 0 < gain i} → ↥s := fun i => ⟨i.val, mem_filter.mpr ⟨mem_univ _,i.property⟩⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun j : ↥s => j.val) h)
  exact ⟨f ∘ e,hf.comp he,fun i => h (e i)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lastLevel185
#print axioms Erdos366.Skeleton.Neutral.last185
