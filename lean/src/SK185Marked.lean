import SK185Box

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

open Finset

variable (W : Matrix (Fin N) A (𝓞 E)) (mark : A → Prop)

def read185 (a : A) : (Fin N → E) →ₗ[E] E where
  toFun z := ∑ j, z j * (W j a : E)
  map_add' v w := by simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' r v := by simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,RingHom.id_apply,mul_sum]

def possible185 (a : A) : Prop :=
  mark a ∧ ∃ z : Fin N → E, ∀ b, read185 W b z = if b = a then 1 else 0

def marked185 : Submodule E (Fin N → E) :=
  Submodule.span E {z | ∃ a, mark a ∧ ∀ b, read185 W b z = if b = a then 1 else 0}

omit [NumberField E] [Fintype A] in
theorem off185 {z : Fin N → E} (hz : z ∈ marked185 W mark)
    (a : A) (ha : ¬possible185 W mark a) : read185 W a z = 0 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t,ht,h⟩ := hz
    have hn : a ≠ t := by rintro rfl; exact ha ⟨ht,z,h⟩
    rw [h,ite_eq_right hn]
  | zero => exact map_zero _
  | add x y _ _ h₁ h₂ => rw [map_add,h₁,h₂,add_zero]
  | smul x y _ h => rw [map_smul,h,smul_zero]

omit [NumberField E] [Fintype A] in
theorem used185 {z : Fin N → E} (hz : z ∈ marked185 W mark) (hne : z ≠ 0) :
    ∃ a, possible185 W mark a := by
  by_contra hn
  apply hne
  clear hne
  induction hz using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a,ha,h⟩ := hv
    exact (hn ⟨a,ha,v,h⟩).elim
  | zero => rfl
  | add x y _ _ h₁ h₂ => rw [h₁,h₂,add_zero]
  | smul x y _ h => rw [h,smul_zero]

omit [NumberField E] [Fintype A] in
/-- Once one generator exists, every null row is a difference of two
generators. This does not require W to be invertible. -/
theorem null185 (hn : ∃ a, possible185 W mark a)
    (z : Fin N → E) (hz : ∀ a, read185 W a z = 0) : z ∈ marked185 W mark := by
  obtain ⟨a,ha,v,hv⟩ := hn
  have h₀ : v ∈ marked185 W mark := Submodule.subset_span ⟨a,ha,hv⟩
  have h₁ : z+v ∈ marked185 W mark :=
    Submodule.subset_span ⟨a,ha,fun b => by rw [map_add,hz,zero_add,hv]⟩
  simpa only [add_sub_cancel_right] using (marked185 W mark).sub_mem h₁ h₀

omit [NumberField E] in
theorem in185 (hn : ∃ a, possible185 W mark a)
    (z : Fin N → E) (hz : ∀ a, ¬possible185 W mark a → read185 W a z = 0) :
    z ∈ marked185 W mark := by
  have h (a : A) : ∃ y ∈ marked185 W mark,
      ∀ b, read185 W b y = if a = b then read185 W b z else 0 := by
    by_cases ha : possible185 W mark a
    · obtain ⟨hm,v,hv⟩ := ha
      refine ⟨read185 W a z • v,(marked185 W mark).smul_mem _
        (Submodule.subset_span ⟨a,hm,hv⟩),fun b => ?_⟩
      rw [map_smul,hv,smul_eq_mul]
      by_cases he : a = b
      · subst a; simp
      · simp [he,Ne.symm he]
    · refine ⟨0,Submodule.zero_mem _,fun b => ?_⟩
      rw [map_zero]
      split
      · subst b; exact (hz a ha).symm
      · rfl
  choose y hy hy' using h
  have h₀ : (∑ a, y a) ∈ marked185 W mark := Submodule.sum_mem _ fun i _ => hy i
  have h₁ : z - ∑ a, y a ∈ marked185 W mark := by
    apply null185 W mark hn
    intro b
    rw [map_sub,map_sum]
    simp [hy']
  simpa only [sub_add_cancel] using (marked185 W mark).add_mem h₁ h₀

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.read185
#print axioms Erdos366.Skeleton.Neutral.possible185
#print axioms Erdos366.Skeleton.Neutral.marked185
#print axioms Erdos366.Skeleton.Neutral.off185
#print axioms Erdos366.Skeleton.Neutral.used185
#print axioms Erdos366.Skeleton.Neutral.null185
#print axioms Erdos366.Skeleton.Neutral.in185
