import SpliceMarks

/-! Unit raw volume cannot by itself give the metric estimate.
At frequency two, compare the top two distinct symmetric cuts. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
open Finset GainLink GainLink.Packet
variable {K S : Type} [Field K] [NumberField K] [Fintype S] {n : ℕ}

def tariff (S : Type) (n : ℕ) (L : ℝ) : Coord n S → ℝ :=
  Sum.elim (fun i => gs n L i.val) (fun _ => 0)

def bill (f : S → Profile (Aut K)) (n : ℕ) (g : Aut K) (L : ℝ) (k : ℕ) :=
  ∑ i : Active (finalOrders f n g 2) k, tariff S n L i.val

theorem bill_eq (f : S → Profile (Aut K)) (g : Aut K) (L : ℝ) (k : ℕ) :
    bill f n g L k =
      ∑ i : Fin (n+1), if k ≤ 2*i.val then gs n L i.val else 0 := by
  unfold bill
  rw [← Finset.sum_subtype (univ.filter (fun i => k ≤ finalOrders f n g 2 i))
    (by simp) (tariff S n L),sum_filter,Fintype.sum_sum_type]
  have he : Trace.cut 192 2 = 1 := by
    norm_num [Trace.cut,Trace.raw,Trace.first,Trace.second,Trace.carry]
  simp [tariff,finalOrders,Global366.Orders.order,Global366.Orders.offset,he,
    show orderAt ((2:ℝ)⁻¹) = 2 by norm_num [orderAt],two_mul]

theorem top_bill (f : S → Profile (Aut K)) (g : Aut K) (L : ℝ) :
    bill f n g L (2*n) = n*L := by
  rw [bill_eq,sum_eq_single (Fin.last n)]
  · simp [gs,two_mul]
  · intro i _ hi
    rw [ite_eq_right]
    simp only [ne_eq,Fin.ext_iff,Fin.val_last] at hi
    omega
  · simp

theorem second_bill (f : S → Profile (Aut K)) (g : Aut K) (L : ℝ) (hn : 2 ≤ n) :
    bill f n g L (2*n-2) = (2*(n:ℝ)-2)*L - Real.log n/2 := by
  let j : Fin (n+1) := ⟨n-1,by omega⟩
  have h : ∀ i : Fin (n+1), (if 2*n-2 ≤ 2*i.val then gs n L i.val else 0) =
      (if 2*n ≤ 2*i.val then gs n L i.val else 0) + (if i=j then gs n L i.val else 0) := by
    intro i
    simp only [Fin.ext_iff,j]
    split_ifs <;> first | omega | simp
  have hs : n.choose (n-1) = n := by rw [Nat.choose_symm (by omega : 1 ≤ n),Nat.choose_one_right]
  rw [bill_eq]
  simp_rw [h]
  rw [sum_add_distrib,← bill_eq f g,top_bill]
  simp [j,gs,hs,Nat.cast_sub (by omega : 1 ≤ n)]
  ring

theorem price_gap (f : S → Profile (Aut K)) (g : Aut K) (L : ℝ) (hn : 2 ≤ n) :
    0 < Real.log n/6 ∧ Real.log n/6 ≤
      max |bill f n g L (2*n)| |bill f n g L (2*n-2)| := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Real.log_pos (show (1:ℝ) < n by linarith)
  rw [top_bill,second_bill f g L hn]
  refine ⟨by linarith,?_⟩
  let m := max |(n:ℝ)*L| |(2*(n:ℝ)-2)*L-Real.log n/2|
  have h₁ : (n:ℝ)*L ≤ m := (le_abs_self _).trans (le_max_left _ _)
  have h₂ : -((2*(n:ℝ)-2)*L-Real.log n/2) ≤ m :=
    (neg_le_abs _).trans (le_max_right _ _)
  change _ ≤ m
  rcases le_total 0 L with ha|ha
  · linarith
  · have hx := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(n:ℝ)-2 by linarith) ha
    linarith

end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms price_gap
