import S14Bands
import S14AddHeights
import S14Overlap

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

def Admissible (b : Set ℝ) (X : ℝ) (f : ℝ → ℝ) : Prop :=
  Window 0 f ∧ (∀ᵐ z ∂logHaar, z ∉ b → f z = 0) ∧
    (∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ X)

theorem Admissible.cut (hf : Admissible b X f) (hX : 0 ≤ X) (hq : 1 < q) (s : ℤ) :
    Admissible b X (piece q s f) := by
  refine ⟨piece_window hq s hf.1,?_,?_⟩
  · filter_upwards [hf.2.1] with x hx
    intro hh
    simp [piece,Set.indicator,hx hh]
  · filter_upwards [hf.2.2] with x hx
    intro hh
    unfold piece Set.indicator
    split
    · exact hx hh
    · rwa [mul_zero]

theorem Admissible.join (hb : IsBand b) (hf : Admissible b X f) (hg : Admissible b X g) :
    Admissible b X (f ⊔ g) := by
  refine ⟨hf.1.sup hg.1,?_,?_⟩
  · filter_upwards [hf.2.1,hg.2.1] with z h k
    intro hz
    rw [Pi.sup_apply,h hz,k hz,sup_idem]
  · filter_upwards [hf.2.2,hg.2.2] with z h k
    intro hz
    change z * max (f z) (g z) ≤ X
    rw [mul_max_of_nonneg _ _ (hb.pos hz).le]
    exact max_le (h hz) (k hz)

theorem high_ok (hb : IsBand b) (hX : 0 ≤ X) (hf : ∀ i ∈ D, Admissible b X (F i)) :
    Admissible b X (high D F) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    rw [high,dite_eq_right Finset.not_nonempty_empty]
    exact ⟨Window.const 0,Eventually.of_forall fun _ _ => rfl,
      Eventually.of_forall fun z _ => by change z * 0 ≤ X; rwa [mul_zero]⟩
  | @insert i U hi ih =>
    have h := hf i (Finset.mem_insert_self ..)
    rw [high,dite_eq_left (Finset.insert_nonempty ..)]
    rcases U.eq_empty_or_nonempty with hu|hu
    · subst U
      simpa only [Finset.insert_empty,Finset.sup'_singleton] using h
    have ht := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [high,dite_eq_left hu] at ht
    rw [Finset.sup'_insert hu]
    exact Admissible.join hb h ht

theorem high_slice (s : ℤ) (D : Finset β') (F : β' → ℝ → ℝ) :
    high D (fun j => slice q s (F j)) = slice q s (high D F) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    funext x
    by_cases hx : x ∈ Ico 1 q <;> simp [high,slice,hx]
  | @insert j U _ ih =>
    simp only [high,dite_eq_left (Finset.insert_nonempty ..)]
    rcases U.eq_empty_or_nonempty with h|h
    · subst U
      simp
    simp only [high,dite_eq_left h] at ih
    rw [Finset.sup'_insert h,Finset.sup'_insert h,ih]
    funext x
    by_cases hx : x ∈ Ico 1 q <;> simp [slice,hx]

end
end Erdos366.Sep
