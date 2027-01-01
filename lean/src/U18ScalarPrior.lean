import P18Source

/-! Pointwise formula in 6.18(a) for one unshifted input and one
unit row at each active slot. No coprimality of ideals is assumed. -/
namespace Erdos366.Layer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Global366 Global366.Jet
open OAI.NumberTheory.Beal.Jets NumberField

def single (p : Nat.Primes) (E ι : Type) [Field E] :
    Col ((prism p).R E) 1 →ₗ[(prism p).R E] (ι → (prism p).R E) :=
  LinearMap.pi fun _ => LinearMap.proj 0

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (τ : ι → Slot p E) (inj : Function.Injective τ)
include inj

theorem single_away (k : ι → ℕ) (i : ι) :
    direction τ i (∏ j ∈ Finset.univ.erase i, (parameter τ j) ^ k j) ≠ 0 := by
  rw [map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [map_pow]
  exact pow_ne_zero _ (fun h => (Finset.mem_erase.mp hj).1 (inj (same_slot τ i j h)))

theorem single_ker (k : ι → ℕ) (c : Col ((prism p).R E) 1) :
    requests (parameter τ) (single p E ι) k c = 0 ↔
      (∏ j, (parameter τ j)^k j) ∣ c 0 := by
  constructor
  · refine counts_induct
      (fun l => requests (parameter τ) (single p E ι) l c = 0 →
        (∏ j, (parameter τ j)^l j) ∣ c 0) (by simp) ?_ k
    intro l i ih hc
    have old : requests (parameter τ) (single p E ι) l c = 0 := by
      change reduceAt (parameter τ) l (single p E ι c) = 0
      rw [← drop_reduce _ _ i]
      change dropAt (parameter τ) l i
        (requests (parameter τ) (single p E ι) (bump l i) c) = _
      rw [hc,map_zero]
    obtain ⟨t,ht⟩ := ih old
    let B := ∏ j ∈ Finset.univ.erase i, (parameter τ j) ^ l j
    have h1 : c 0 = (parameter τ i)^l i * (B*t) := by
      rw [ht,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),mul_assoc]
    have h2 := (next_zero (parameter τ) (direction τ) (single p E ι)
      l i c old (regular τ i) (vanishes τ i) (B*t) h1).mp hc
    rw [map_mul,mul_eq_zero_iff_left (single_away τ inj l i),vanishes] at h2
    obtain ⟨u,hu⟩ := h2
    have h3 : (∏ j ∈ Finset.univ.erase i, (parameter τ j)^bump l i j) = B := by
      apply Finset.prod_congr rfl
      intro j hj
      simp only [bump,ite_eq_right (Finset.mem_erase.mp hj).1,Nat.add_zero]
    refine ⟨u,?_⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),h3,h1,hu]
    simp only [bump,ite_true,pow_succ]
    ring
  · intro h
    rw [req_zero]
    intro j
    exact dvd_trans (Finset.dvd_prod_of_mem (fun l => (parameter τ l)^k l)
      (Finset.mem_univ j)) h

theorem single_pivot (k : ι → ℕ) (i : ι) :
    let z := direction τ i (∏ j ∈ Finset.univ.erase i, (parameter τ j) ^ k j)
    z ≠ 0 ∧ ∀ a, a ∈ readings (parameter τ) (direction τ) (single p E ι) k i ↔ z ∣ a := by
  let B := ∏ j ∈ Finset.univ.erase i, (parameter τ j) ^ k j
  refine ⟨single_away τ inj k i,fun a => ?_⟩
  constructor
  · rintro ⟨c,b,hc,hb,rfl⟩
    obtain ⟨t,ht⟩ := (single_ker τ inj k c).mp hc
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),mul_assoc] at ht
    have e : b = B*t := ((regular τ i).pow (k i)).left (hb.symm.trans ht)
    exact ⟨direction τ i t,by rw [e,map_mul]⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨t,rfl⟩ := onto τ i w
    refine ⟨fun _ => (parameter τ i)^k i * (B*t),B*t,?_,rfl,(map_mul _ _ _).symm⟩
    rw [single_ker τ inj]
    refine ⟨t,?_⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),mul_assoc]

end
end Erdos366.Layer



namespace Erdos366.Layer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Global366 Global366.Jet
open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type}
variable [Fintype ι] [DecidableEq ι]

def dots (k : ι → ℕ) (c : ι → ℝ) := ∑ j, (k j:ℝ) * c j

omit [DecidableEq ι] in
theorem dots_add (k : ι → ℕ) (c d : ι → ℝ) :
    dots k (fun i => c i + d i) = dots k c + dots k d := by
  simp [dots,mul_add,Finset.sum_add_distrib]

theorem dots_bump (k : ι → ℕ) (i : ι) (c : ι → ℝ) :
    dots (bump k i) c = dots k c + c i := by
  simp [dots,bump,add_mul,Finset.sum_add_distrib,ite_mul]

variable [IsGalois ℚ E] (τ : ι → Slot p E)

def edge (i j : ι) : ℝ := if j = i then 0 else
  contact (τ j).1 (τ j).2 (τ i).1 (τ i).2

omit [Fintype ι] in
theorem edge_sym (i j : ι) : edge τ i j = edge τ j i := by
  by_cases h : i = j
  · rw [h]
  simp only [edge,ite_eq_right h,ite_eq_right (Ne.symm h)]
  exact contact_symm

def pairs (k : ι → ℕ) : ℝ :=
  dots k (fun i => dots k (edge τ i)) / 2

theorem pairs_bump (k : ι → ℕ) (i : ι) :
    pairs τ (bump k i) = pairs τ k + dots k (edge τ i) := by
  have h : (fun j => dots (bump k i) (edge τ j)) =
      fun j => dots k (edge τ j) + edge τ i j := by
    funext j
    rw [dots_bump,edge_sym τ i j]
  rw [pairs,pairs,h,dots_bump,dots_add,show edge τ i i = 0 from ite_eq_left rfl]
  ring

theorem product_charge (inj : Function.Injective τ) (k : ι → ℕ) (i : ι) :
    (p.val:ℝ)^(-(τ i).1) *
    (-Real.log ‖(direction τ i (∏ j ∈ Finset.univ.erase i,
        (parameter τ j) ^ k j) : ℂ_[p])‖) = dots k (edge τ i) := by
  let d := slotEv (prism p) (τ i).1 (τ i).2
  have ne (j) (hj : j ∈ Finset.univ.erase i) : ‖d (parameter τ j ^ k j)‖ ≠ 0 := by
    rw [map_pow]
    exact norm_ne_zero_iff.mpr (pow_ne_zero _ (distinct (s := (τ j).1) (g := (τ j).2)
      (t := (τ i).1) (h := (τ i).2) (inj.ne (Finset.ne_of_mem_erase hj))))
  change _ * (-Real.log ‖d _‖) = _
  rw [map_prod,norm_prod,Real.log_prod ne,← Finset.sum_neg_distrib,Finset.mul_sum,dots,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [show edge τ i i = 0 from ite_eq_left rfl,mul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [edge,ite_eq_right (Finset.ne_of_mem_erase hj),map_pow,norm_pow,Real.log_pow,zpow_neg]
  change _ = _ * (-Real.log ‖d (parameter τ j)‖ / _)
  ring

end
end Erdos366.Layer


namespace Erdos366.Layer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Global366 Global366.Jet
open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type}
variable [Fintype ι] [DecidableEq ι] [IsGalois ℚ E]

/-- One unit row per distinct slot. Every previous layer at a
different slot contributes one contact to the next increment. -/
theorem scalar_pairs (τ : ι → Slot p E) (inj : Function.Injective τ) (q : ι → ℕ) :
    colength τ (single p E ι) q = pairs τ q := by
  have hp (k : ι → ℕ) (i : ι) :
      PrincipalRead (parameter τ) (direction τ) (single p E ι) k i :=
    ⟨_,(single_pivot τ inj k i).1,(single_pivot τ inj k i).2⟩
  refine counts_induct (fun k => colength τ (single p E ι) k = pairs τ k) ?_ ?_ q
  · rw [colength,measured _ _ _ _ (initial τ (single p E ι)),zero_mul]
    simp [pairs,dots]
  · intro k i ih
    have ht := single_pivot τ inj k i
    rw [increment τ _ hp k i _ ht.1 ht.2,product_charge τ inj k i,ih,pairs_bump]

open MeasureTheory

/-- For any fixed finite indexing of the slots on a band, allow
orders including zero. The proof compares the integrands pointwise. -/
theorem integrated_pairs {X : Type} [MeasurableSpace X] (μ : Measure X)
    (I : Set X) (τ : X → ι → Slot p E) (inj : ∀ x ∈ I, Function.Injective (τ x))
    (q : X → ι → ℕ) (hI : MeasurableSet I) :
    (∫ x in I, colength (τ x) (single p E ι) (q x) ∂μ) =
      ∫ x in I, pairs (τ x) (q x) ∂μ :=
  setIntegral_congr_fun hI (fun x hx => scalar_pairs (τ x) (inj x hx) (q x))

end
end Erdos366.Layer
