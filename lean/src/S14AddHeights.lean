import S14AddMaster

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles

open Erdos366.Jets Erdos366.Action Erdos366.Cyclic Erdos366.Rho
variable {E : Type} [Field E] [NumberField E] {l m : ℕ} {b : Set ℝ}
variable (Z : ScaledModel v κ)

variable {α : Type*} {X : ℝ}

/-- Maximum of a finite family of heights, with zero for an empty family. -/
def high (S : Finset α) (f : α → ℝ → ℝ) : ℝ → ℝ :=
  if h : S.Nonempty then S.sup' h f else 0

theorem high_pack (B : Frame Z (l+1) m b) (I : Sector)
    (hx : X ∈ Icc 0 (ceiling v.resPrime (l+1) m))
    (S : Finset α) (P : α → BProbe Z.series I (fun i => Over E (T Z (l+1) i)))
    (f : α → ℝ → ℝ)
    (h : ∀ i ∈ S, ∃ k, ∃ hk : Window 0 k, ∃ he : ∀ r, 0 < r → k r ≤ level b X r,
      f i =ᵐ[logHaar] k ∧ P i = pack E I (fits_under B hx hk he))
    (hS : S.Nonempty) :
    ∃ k, ∃ hk : Window 0 k, ∃ he : ∀ r, 0 < r → k r ≤ level b X r,
      high S f =ᵐ[logHaar] k ∧ S.sup P = pack E I (fits_under B hx hk he) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert i U _ ih =>
    rcases U.eq_empty_or_nonempty with hU | hU
    · subst U
      rw [high,dite_eq_left hS]
      simp only [Finset.insert_empty,Finset.sup'_singleton,Finset.sup_singleton]
      exact h i (Finset.mem_singleton_self _)
    obtain ⟨k,hk,he,hfk,hpk⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨g,hg,hd,hfg,hpg⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) hU
    refine ⟨k ⊔ g,hk.sup hg,fun r hr => sup_le (he r hr) (hd r hr),?_,?_⟩
    · rw [high,dite_eq_left hS,Finset.sup'_insert hU]
      rw [high,dite_eq_left hU] at hfg
      filter_upwards [hfk,hfg] with r er er'
      simp only [Pi.sup_apply,er,er']
    · rw [Finset.sup_insert,hpk,hpg,pack,pack,← join_multi,← join_master]
      rfl

end
end Erdos366.Sep
