import S14High
import R68Source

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
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}

open Erdos366.Rho
variable {α' β' : Type*}

variable {q : ℝ} {F : β' → ℝ → ℝ} {D : Finset β'}

variable [IsGalois ℚ E]
variable (Z) (I : Sector) (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
variable {S : Finset ℤ}

theorem merge (a : ℝ) (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hj : j ≤ J)
    (hl : J+n-1 ≤ l+1) (hm : l+1 < m)
    (hb : IsBand b) (hD : D.Nonempty)
    (hf : ∀ i ∈ D, Admissible b (top v.resPrime n (l+1) m) (F i)) :
    arithmetic Z I ι σ a j (l+1) m (high D F) =
      stack (up a) D fun i => arithmetic Z I ι σ a j (l+1) m (F i) := by
  classical
  have hX : 0 ≤ top v.resPrime n (l+1) m := by
    have := Real.log_pos (prime_gt v.resPrime)
    unfold top
    positivity
  induction D using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hD).elim
  | @insert i D _ ih =>
    rcases D.eq_empty_or_nonempty with hd|hd
    · subst D
      simp [high,stack]
    have h := hf i (Finset.mem_insert_self ..)
    have h' := fun j (hj : j ∈ D) => hf j (Finset.mem_insert_of_mem hj)
    have hU := high_ok hb hX h'
    have hjoin := (profile_laws Z I ι σ a hκ hJ hn hj hl hm hb h.1 h.2.1 h.2.2).2.2
      _ hU.1 hU.2.1 hU.2.2
    have ih' := ih hd h'
    simp only [high,stack,dite_eq_left hd] at ih' hjoin
    rw [high,dite_eq_left hD,Finset.sup'_insert hd,hjoin,ih',stack,dite_eq_left hD,
      Finset.sup'_insert hd]

end
end Erdos366.Sep
