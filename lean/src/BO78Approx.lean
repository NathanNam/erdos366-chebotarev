import BO78Cover
import BO78Places

namespace Erdos366.RingGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
open NumberField OAI.NumberTheory.Transcendence.Arith
open IsLocalRing
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

/-- Simultaneous approximation starts with order one in the extension,
using only the constant coefficient from the global base. -/
theorem actual_one (s : Finset (FinPlace K)) {b : ℕ} (hb : 0 < b)
    (δ : 𝓞 K) (h : ∀ v ∈ s, OneStep v δ) :
    AtOne (actual s hb δ h) := by
  let A := actual s hb δ h
  intro x
  let a : ∀ v : ↥s, IntegersAt v.val :=
    fun v => chooseRep (R := IntegersAt v.val) ((localData A v).res (x v))
  let f : ∀ v : FinPlace K, v.place.Completion :=
    fun v => if e : v ∈ s then (a ⟨v,e⟩ : v.place.Completion) else 0
  have fa (v : ↥s) : f v.val = a v := by simp only [f,dite_eq_left v.property]
  have le : ∀ v ∈ s, ‖f v‖ ≤ 1 := by
    intro v e
    rw [fa ⟨v,e⟩]
    exact Local.norm_coe_le_one (a ⟨v,e⟩)
  obtain ⟨y,hy⟩ := FinPlace.approx_integer_set s.finite_toSet f le
    (ε := fun _ => 1) (fun _ _ => zero_lt_one)
  refine ⟨base b δ y,fun v => ?_⟩
  have r : residue (IntegersAt v.val) (embed v.val y) = residue _ (a v) := by
    rw [Local.residue_eq_iff_norm]
    have t := hy v.val v.property
    rw [fa v] at t
    exact t
  apply ((localData A v).ker _).mp
  have sub (u z : Extension b (embed v.val δ)) :
      red hb (order_one v.val δ (h v.val v.property)) (u-z) = 0 ↔
      red hb (order_one v.val δ (h v.val v.property)) u =
      red hb (order_one v.val δ (h v.val v.property)) z := by
    rw [map_sub,sub_eq_zero]
  refine (sub (x v) (extend b δ (embed v.val) (base b δ y))).mpr ?_
  rw [extend_base,red_base,r]
  exact (@chooseRep_spec (A.R v) (A.rings v) (A.domains v) (A.dvrs v) ((localData A v).res (x v))).symm

theorem actual_onto (s : Finset (FinPlace K)) {b : ℕ} (hb : 0 < b)
    (δ : 𝓞 K) (h : ∀ v ∈ s, OneStep v δ) (n : ↥s → ℕ) :
    Function.Surjective (reduction (actual s hb δ h) n) :=
  all_lengths _ (actual_one s hb δ h) n

end
end Erdos366.RingGate
