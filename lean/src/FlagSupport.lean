import LiftRows

/-! Arbitrary priorities with ties. An active linear combination supported
strictly below t has zero coefficients in every block from t on. -/
namespace Global366.SlotEnergy.Component
open Submodule Set Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {K I J : Type} [Field K]

def before (K : Type) [Field K] {I : Type} (p : I → ℕ) (t : ℕ) :
    Submodule K (I → K) where
  carrier := {x | ∀ i, t ≤ p i → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply,hx i hi,hy i hi,add_zero]
  smul_mem' := by
    intro a x hx i hi
    rw [Pi.smul_apply,hx i hi,smul_zero]

def piece (K : Type) [Field K] {I : Type} (p : I → ℕ) (t : ℕ) :
    (I → K) →ₗ[K] (I → K) where
  toFun x i := if p i = t then x i else 0
  map_add' x y := by funext i; simp; split <;> simp
  map_smul' a x := by funext i; simp

theorem piece_apply (p : I → ℕ) (t : ℕ) (x : I → K) (i : I) :
    piece K p t x i = if p i = t then x i else 0 := rfl

theorem piece_zero {p : I → ℕ} {t r : ℕ} {x : I → K}
    (h : x ∈ before K p t) (hr : t ≤ r) : piece K p r x = 0 := by
  funext i
  rw [piece_apply]
  split
  · exact h i (by omega)
  · rfl

theorem down {p : I → ℕ} {t : ℕ} {x : I → K}
    (h : x ∈ before K p (t+1)) (hz : piece K p t x = 0) :
    x ∈ before K p t := by
  intro i hi
  rcases hi.eq_or_lt with he|hl
  · simpa only [piece_apply,ite_eq_left he.symm,Pi.zero_apply] using congrFun hz i
  · exact h i hl

def Graded (p : I → ℕ) (U : Submodule K (I → K)) (t : ℕ) :=
  (U ⊓ before K p (t+1)).map (piece K p t)

structure Leads (p : I → ℕ) (w : J → ℕ) (a b : J → I → K) : Prop where
  support : ∀ i, a i ∈ before K p (w i+1)
  head : ∀ i, piece K p (w i) (a i) = b i

variable [Fintype J] {p : I → ℕ} {w : J → ℕ} {a b : J → I → K}
theorem high_coeff (h : Leads p w a b) (hi : LinearIndependent K b)
    (c : J → K) {t : ℕ} (hx : ∑ i, c i • a i ∈ before K p t) :
    ∀ i, t ≤ w i → c i = 0 := by
  classical
  let s := univ.filter (fun i => c i ≠ 0)
  intro i ht
  by_contra hn
  have his : i ∈ s := mem_filter.mpr ⟨mem_univ _,hn⟩
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image w ⟨i,his⟩
  have hz := piece_zero hx (ht.trans (hmax i his))
  rw [map_sum] at hz
  let d (l : J) := if w l = w j then c l else 0
  have he : ∑ l, d l • b l = 0 := by
    refine Eq.trans ?_ hz
    refine sum_congr rfl fun l _ => ?_
    rw [map_smul]
    by_cases hl : w l = w j
    · rw [show d l = c l by simp [d,hl],← hl,h.head]
    rw [show d l = 0 by simp [d,hl],zero_smul]
    by_cases hc : c l = 0
    · rw [hc,zero_smul]
    have le := hmax l (mem_filter.mpr ⟨mem_univ _,hc⟩)
    rw [piece_zero (h.support l) (by omega : w l + 1 ≤ w j),smul_zero]
  have h0 := Fintype.linearIndependent_iff.mp hi d he j
  exact (mem_filter.mp hj).2 (by simpa [d] using h0)

theorem independent (h : Leads p w a b) (hi : LinearIndependent K b) :
    LinearIndependent K a := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  exact high_coeff h hi c (t:=0) (by rw [hc]; exact zero_mem _) i (Nat.zero_le _)

theorem earlier_span (h : Leads p w a b) (hi : LinearIndependent K b)
    {x : I → K} {t : ℕ} (hx : x ∈ span K (Set.range a)) (hs : x ∈ before K p t) :
    x ∈ span K {v | ∃ i, w i < t ∧ a i = v} := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  have hc := high_coeff h hi c hs
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases lt_or_ge (w i) t with hl|hl
  · exact Submodule.smul_mem _ _ (subset_span ⟨i,hl,rfl⟩)
  · rw [hc i hl,zero_smul]
    exact zero_mem _

theorem lift_difference (h : Leads p w a b) (hi : LinearIndependent K b)
    {a' : J → I → K} (h' : Leads p w a' b)
    (he : span K (Set.range a) = span K (Set.range a')) (i : J) :
    a' i - a i ∈ span K {v | ∃ j, w j < w i ∧ a j = v} := by
  apply earlier_span h hi
  · exact sub_mem (by rw [he]; exact subset_span ⟨i,rfl⟩) (subset_span ⟨i,rfl⟩)
  apply down (sub_mem (h'.support i) (h.support i))
  rw [map_sub,h'.head,h.head,sub_self]

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.high_coeff
#print axioms Global366.SlotEnergy.Component.independent
#print axioms Global366.SlotEnergy.Component.earlier_span
#print axioms Global366.SlotEnergy.Component.lift_difference
