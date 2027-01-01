import P18Witness
import S14Quot

namespace Erdos366.Layer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet

open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

abbrev Slot (p : Nat.Primes) (E : Type) [Field E] := ℤ × Fontaine.Branch p E

def direction (τ : ι → Slot p E) (i : ι) := integralEval (τ i).1 (τ i).2

theorem ocValued (p : Nat.Primes) : ValuationRing (OC p) where
  cond' a b := by
    have h : a ∣ b ∨ b ∣ a := by
      rw [OAI.NumberTheory.Transcendence.Arith.Local.dvd_iff_norm_le,
        OAI.NumberTheory.Transcendence.Arith.Local.dvd_iff_norm_le]
      exact le_total ..
    rcases h with ⟨x,hx⟩ | ⟨x,hx⟩
    · exact ⟨x,Or.inl hx.symm⟩
    · exact ⟨x,Or.inr hx.symm⟩

variable (τ : ι → Slot p E)

theorem onto (i : ι) : Function.Surjective (direction τ i) := by
  intro a
  obtain ⟨b,_,hb⟩ := lift_value (prism p) (τ i).1 a a.property
  refine ⟨algebraMap (prism p).A ((prism p).R E) b,Subtype.ext ?_⟩
  exact (slotEv_incl (prism p) (τ i).1 (τ i).2 b).trans hb

theorem taps_ne (u : Fin m → Tilt p) (hu : ∀ j, u j ≠ 0) (i : ι) (j : Fin m) :
    direction τ i (cutoff p ((prism p).R E) (u j)) ≠ 0 := by
  intro h
  exact eval_ne (prism p) (τ i).1 (bracket_mem p (u j)) (bracket_ne_zero p (hu j))
    ((slotEv_incl (prism p) (τ i).1 (τ i).2 _).symm.trans (congrArg Subtype.val h))

variable [IsGalois ℚ E]

def parameter (i : ι) := slotXi (prism p) (τ i).1 (τ i).2

theorem regular (i : ι) : IsRegular (parameter τ i) :=
  isRegular_iff_mem_nonZeroDivisors.mpr (slotXi_regular ..)

theorem vanishes (i : ι) (x) : direction τ i x = 0 ↔ parameter τ i ∣ x := by
  constructor
  · intro h
    exact (slotEv_zero (prism p) (τ i).1 (τ i).2 x).mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext ((slotEv_zero (prism p) (τ i).1 (τ i).2 x).mpr h)

theorem same_slot (i j : ι) (h : direction τ i (parameter τ j) = 0) : τ j = τ i := by
  by_contra hn
  exact distinct (s := (τ j).1) (g := (τ j).2) (t := (τ i).1) (h := (τ i).2)
    hn (congrArg Subtype.val h)

end
end Erdos366.Layer
