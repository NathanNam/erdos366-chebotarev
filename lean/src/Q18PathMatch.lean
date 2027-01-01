import Q18Defs

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {E : Type} [Field E] {J K V : Type} [AddCommGroup V] [Module E V]

theorem path_level_one (q : J → ℕ) (b : J → V) (hq : ∀ j, 0 < q j) :
    level E q 0 b = level E q 1 b := by
  unfold level
  congr 1
  exact Set.ext fun x => ⟨fun ⟨j,h⟩ => ⟨⟨j.val,hq _⟩,h⟩,
    fun ⟨j,h⟩ => ⟨⟨j.val,Nat.zero_le _⟩,h⟩⟩

/-- Any order-preserving alignment gives the same nested span condition. -/
theorem align_levels (q : J → ℕ) (r : K → ℕ) (b : J → V) (c : K → V)
    (hq : ∀ j, 0 < q j) (hr : ∀ k, 0 < r k)
    (hb : LinearIndependent E b) (hc : LinearIndependent E c)
    (h : ∀ l, 0 < l → level E q l b = level E r l c)
    (e : J ≃ K) (he : ∀ j, r (e j) = q j) :
    Moves E q b (c ∘ e) := by
  refine ⟨hb,hc.comp e e.injective,fun l => ?_⟩
  have hl : level E q l b = level E r l c := by
    cases l with
    | zero => rw [path_level_one q b hq,path_level_one r c hr,h 1 Nat.one_pos]
    | succ m => exact h _ (Nat.succ_pos m)
  rw [hl]
  unfold level
  congr 1
  apply Set.ext
  intro x
  constructor
  · rintro ⟨⟨k,hk⟩,rfl⟩
    obtain ⟨j,rfl⟩ := e.surjective k
    rw [he] at hk
    exact ⟨⟨j,hk⟩,rfl⟩
  · rintro ⟨⟨j,hj⟩,rfl⟩
    exact ⟨⟨e j,by rw [he]; exact hj⟩,rfl⟩

variable [Fintype J] [Fintype K]

theorem path_counts (q : J → ℕ) (n : ℕ) :
    Fintype.card {j // q j = n} + Fintype.card {j // n+1 ≤ q j} =
      Fintype.card {j // n ≤ q j} := by
  simp only [Fintype.card_subtype]
  let s := Finset.univ.filter (fun j => n ≤ q j)
  have h : s.filter (fun j => q j = n) = Finset.univ.filter (fun j => q j = n) := by
    ext j
    simp [s]
    omega
  have k : s.filter (fun j => ¬q j = n) = Finset.univ.filter (fun j => n+1 ≤ q j) := by
    ext j
    simp [s]
    omega
  rw [← h, ← k]
  exact Finset.card_filter_add_card_filter_not _

theorem path_card (q : J → ℕ) (b : J → V) (hb : LinearIndependent E b) (n : ℕ) :
    Fintype.card {j // n ≤ q j} = Module.finrank E (level E q n b) :=
  (finrank_span_eq_card (hb.comp (fun j : {j // n ≤ q j} => j.val)
    Subtype.val_injective)).symm

/-- For positive orders, the level hypothesis itself ensures the two lists
can be aligned by order, even with different initial index types. -/
theorem match_levels (q : J → ℕ) (r : K → ℕ) (b : J → V) (c : K → V)
    (hq : ∀ j, 0 < q j) (hr : ∀ k, 0 < r k)
    (hb : LinearIndependent E b) (hc : LinearIndependent E c)
    (h : ∀ l, 0 < l → level E q l b = level E r l c) :
    ∃ e : J ≃ K, (∀ j, r (e j) = q j) ∧ Moves E q b (c ∘ e) := by
  have counts (n : ℕ) : Fintype.card {j // n ≤ q j} = Fintype.card {k // n ≤ r k} := by
    rw [path_card q b hb,path_card r c hc]
    cases n with
    | zero => rw [path_level_one q b hq,path_level_one r c hr,h 1 Nat.one_pos]
    | succ m => rw [h _ (Nat.succ_pos m)]
  have sizes (n : ℕ) : Fintype.card {j // q j = n} = Fintype.card {k // r k = n} := by
    have hh := path_counts q n
    rw [counts (n+1), counts n, ← path_counts r n] at hh
    exact Nat.add_right_cancel hh
  let f := fun n => Fintype.equivOfCardEq (sizes n)
  let e := (Equiv.sigmaFiberEquiv q).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv r))
  have he (j : J) : r (e j) = q j := (f (q j) ⟨j,rfl⟩).property
  exact ⟨e, he, align_levels q r b c hq hr hb hc h e he⟩

end
end Erdos366.Flag
