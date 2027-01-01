import IsolateJoinGrades
import SpliceEnd

namespace Global366.SlotEnergy.Component.Join
open Submodule GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K I J P Q : Type} [Field K]

open Splice Interlace
variable {n : ℕ} (e : I ↪ J)

def columns (n : ℕ) : Coord n I ↪ Coord n J where
  toFun := Sum.map id e
  inj' := by rintro (i|i) (j|j) <;> simp [e.injective.eq_iff]

theorem left (i : Fin (n+1)) : columns e n (.inl i) = .inl i := rfl
theorem right (i : I) : columns e n (.inr i) = .inr (e i) := rfl

theorem rank_preserved {p : Option I → ℕ} {r : Option J → ℕ}
    (hr : ∀ i j, p i ≤ p j ↔ r (i.map e) ≤ r (j.map e)) :
    Preserves (columns e n) (priorities n p) (priorities n r) := by
  intro i j
  cases i <;> cases j <;> exact hr _ _

variable [NumberField K] {x y c d : K}

theorem include_monomial (g : Aut K) (i : Coord n I) :
    (monomials J n x y c d g).row (columns e n i) =
      pad (columns e n) ((monomials I n x y c d g).row i) := by
  funext j
  by_cases hj : j ∈ Set.range (columns e n)
  · obtain ⟨k,rfl⟩ := hj
    rw [on_image]
    cases i <;> cases k <;> simp [Matrix.row,monomials,left,right,Matrix.one_apply]
  rw [off_image _ _ _ hj]
  cases j with
  | inl j => exact False.elim (hj ⟨.inl j,rfl⟩)
  | inr j =>
    cases i with
    | inl i => rfl
    | inr i =>
      have he : e i ≠ j := fun h => hj ⟨.inr i,congrArg Sum.inr h⟩
      simp [Matrix.row,monomials,right,he]

variable {A : Net.System K n} {g : Aut K} {u : Freq} {mask : Aut K → Prop}

theorem output_support {f : J → Profile (Aut K)} {e : A.S ↪ J} (hm : mask g)
    (hs : Supported e (A.dst (g,u)) (fun j => f j g u.val)) :
    Supported (columns e n) (A.outgoing (goal (profile mask) n) (g,u))
      (finalOrders f n g u.val) := by
  constructor
  · rintro (i|i)
    · change _ = (profile mask (g,u)).goal n i
      rw [profile,ite_eq_left hm]
      rfl
    · exact hs.inside i
  · rintro (i|i) hi
    · exact ⟨.inl i,rfl⟩
    · obtain ⟨a,ha⟩ := hs.outside i hi
      exact ⟨.inr a,congrArg Sum.inr ha⟩

end
end Global366.SlotEnergy.Component.Join
open Global366.SlotEnergy.Component.Join
#print axioms rank_preserved
#print axioms include_monomial
#print axioms output_support
