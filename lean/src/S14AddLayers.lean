import S14Add

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
open Erdos366.Action
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R] (C : Coeff u R X)
variable {P Q : BProbe L I X} {a b : R} {α β : Type*}

theorem order_zero (P : BProbe L I X) (r : R) : C.ker (r^0) P = ⊥ := by
  rw [pow_zero]
  have h := C.kill_ker 1 P
  rw [Coeff.star_one] at h
  exact h

theorem pull_down (r : R) (P : BProbe L I X) (hP : P.Stable)
    (j : ℕ) (x : ℝ) (h : ∀ k ≤ j, (C.ker (r^k) P).cap = k * x) :
    C.star r (C.ker (r^j) P) = C.ker (r^(j-1)) P := by
  cases j with
  | zero => rw [order_zero,Coeff.star_bot]
  | succ j =>
    rw [Nat.add_sub_cancel]
    have hlo : C.ker r P ≤ C.ker (r^(j+1)) P := C.ker_dvd (dvd_pow_self _ (by omega)) P
    have hker := C.ker_interval hlo (C.ker_le _ _)
    refine BProbe.eq_of_cap_le (C.le_ker.mpr ⟨(C.star_mono r (C.ker_le _ _)).trans
      (C.star_le hP r),?_⟩) ?_
    · rw [← Coeff.star_mul,← pow_succ',Coeff.kill_ker]
    have h1 := h 1 (by omega)
    rw [pow_one,Nat.cast_one,one_mul] at h1
    rw [Coeff.cap_star,← Coeff.cap_ker,hker,h1,h _ (le_refl _),h _ (by omega),Nat.cast_succ]
    linarith

theorem first_killed (r η : R) (S : Finset α) (o : α → ℕ) (P : α → BProbe L I X)
    (h : ∀ U ⊆ S, C.ker r (U.sup P) = C.star η (U.sup P)) :
    C.ker r (S.sup fun i => C.ker (r ^ o i) (P i)) =
      C.ker r ((S.filter fun i => 0 < o i).sup P) := by
  let U := S.filter fun i => 0 < o i
  apply C.ker_interval
  · rw [h U (Finset.filter_subset _ _),Coeff.star_finset_sup]
    refine Finset.sup_le fun i hi => ?_
    obtain ⟨his,hio⟩ := Finset.mem_filter.mp hi
    have h1 := h {i} (Finset.singleton_subset_iff.mpr his)
    rw [Finset.sup_singleton] at h1
    rw [← h1]
    exact (C.ker_dvd (dvd_pow_self r hio.ne') _).trans
      (Finset.le_sup (f := fun i => C.ker (r ^ o i) (P i)) his)
  · refine Finset.sup_le fun i hi => ?_
    by_cases ho : 0 < o i
    · exact (C.ker_le _ _).trans (Finset.le_sup (f := P) (Finset.mem_filter.mpr ⟨hi,ho⟩))
    · rw [Nat.eq_zero_of_not_pos ho,order_zero]
      exact bot_le

end
end Erdos366.Sep
