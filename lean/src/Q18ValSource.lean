import Q18ValChoices

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

variable [IsGalois ℚ E] [Fintype ι] [DecidableEq ι] (τ : ι → Layer.Slot p E)
    (q : ι → ℕ) (F : Coordinates p E m) (u : Fin m → Tilt p)

/-- A full substitution, with all coefficients in the number field. Equal slot
and at least the requested order are required only on the support. -/
theorem replacement (hu : ∀ j, u j ≠ 0) (b c : ι → Fin m → E)
    (hb : Independent τ b) (hc : Independent τ c) (i : ι) (d : ι → E)
    (hd : d i ≠ 0) (hq : ∀ j, q j < q i → d j = 0) (ht : ∀ j, τ j ≠ τ i → d j = 0)
    (he : ∀ j, j ≠ i → c j = b j) (hi : c i = ∑ j, d j • b j) :
    volume τ q F u c = volume τ q F u b +
      (q i : ℝ) * ((p.val:ℝ)^(-(τ i).1) * (-Real.log ‖(τ i).2 (d i)‖)) := by
  let B := standard p b
  let D := standard p c
  let C : Clearing p c := {
    scale := fun j => if j = i then D.scale j else B.scale j
    ne := fun j => by
      split
      · exact D.ne j
      · exact B.ne j
    lift := fun j => if j = i then D.lift j else B.lift j
    rep := fun j k => by
      split
      · exact D.rep j k
      · rename_i hj
        rw [he j hj]
        exact B.rep j k
  }
  refine Eq.trans (adjusted_eq τ q F u hu c hc C D) ?_
  exact adjusted_move τ q F u B C i d hu hb hc hd hq ht he hi (fun _ hj => ite_eq_right hj)


open OAI.NumberTheory.Transcendence.Arith
variable (hu : ∀ j, u j ≠ 0) (b : ι → Fin m → E) (hb : Independent τ b)
include hu hb

/-- Any multipliers integralizing the rows at *all* places above p
give the same result. Representatives need not be given in advance. -/
theorem all_clearing (l : ι → E) (hl : ∀ i, l i ≠ 0)
    (hp : ∀ i j, ∀ v : FinPlace E, v.resPrime.val = p.val → v.abv (l i * b i j) ≤ 1) :
    ∃! a : ι → Fin m → (prism p).R E,
      (∀ i j, Represents p (l i * b i j) (a i j)) ∧
      volume τ q F u b = colength τ (corrected a F u) q -
        ∑ i, (q i : ℝ) * ((p.val:ℝ)^(-(τ i).1) * (-Real.log ‖(τ i).2 (l i)‖)) := by
  obtain ⟨a,ha,hunique⟩ := row_lift p (fun i j => l i * b i j) hp
  exact ⟨a,⟨ha,clear_rows τ q F u hu b hb ⟨l,hl,a,ha⟩⟩,fun a' ha' => hunique a' ha'.1⟩

/-- Simultaneous diagonal changes over the field with arbitrary denominators. -/
theorem diagonal_change (l : ι → E) (hl : ∀ i, l i ≠ 0) :
    volume τ q F u (fun i => l i • b i) =
      volume τ q F u b + ∑ i, charge τ q i (l i) := by
  let c := fun i => l i • b i
  let C := standard p c
  let B : Clearing p b := {
    scale := fun i => C.scale i * l i
    ne := fun i => mul_ne_zero (C.ne i) (hl i)
    lift := C.lift
    rep := fun i j => by rw [mul_assoc]; exact C.rep i j
  }
  change adjusted τ q F u C = adjusted τ q F u (standard p b) + _
  rw [adjusted_eq τ q F u hu b hb B (standard p b)]
  have he (i) : charge τ q i (B.scale i) =
      charge τ q i (C.scale i) + charge τ q i (l i) :=
    charge_mul τ q i (C.ne i) (hl i)
  unfold adjusted
  rw [show B.lift = C.lift from rfl,Finset.sum_congr rfl (fun i _ => he i),
    Finset.sum_add_distrib,sub_add_eq_sub_sub,sub_add_cancel]
end
end Erdos366.Flag
