import AH21Scale

namespace Erdos366.GraphLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open scoped Classical
open Erdos366.Flag
open Erdos366.Layer Erdos366.BlockFlag Erdos366.Cells Erdos366.Primary
open Global366 OAI.NumberTheory.Beal.Jets NumberField
open Set MeasureTheory
variable {p : Nat.Primes} {E β γ : Type} [Field E] {m k r : ℕ}
  {A : Family p β} (g : β → Fontaine.Branch p E) (q : β → ℕ)
  (pos : β → Fin m) (D : Fin m → Fin k → 𝓞 E)
  (i : Cell A false γ)
variable (color : ℝ → γ) (s : ℤ) (v : Fontaine.Branch p E) (x : ℝ)

abbrev Original (A : Family p β) (g : β → Fontaine.Branch p E) (q : β → ℕ)
    (x : ℝ) (v : Fontaine.Branch p E) :=
  {j : β // x ∈ A.active j ∧ g j = v ∧ 0 < q j}

theorem belongs (hx : x ∈ sourceBand p (piece color i) s) (j : β) :
    (s,j) ∈ i.val ↔ x ∈ A.active j := by
  obtain ⟨u,hu,rfl⟩ := hx
  rw [← hu.1.2]
  rfl

/-- Identify the entire list, preserving the original label, including
at endpoints of pieces and at the left endpoint of the base band. -/
def slot_labels (hx : x ∈ sourceBand p (piece color i) s) :
    Fibre (location g q i) (s,v) ≃ Original A g q x v where
  toFun z := by
    have he : (z.val.val.val.1,g z.val.val.val.2) = (s,v) := z.property
    have hs : z.val.val.val.1 = s := congrArg Prod.fst he
    refine ⟨z.val.val.val.2,(belongs i color s x hx _).mp ?_,congrArg Prod.snd he,z.val.property⟩
    exact (congrArg (fun a => (a,z.val.val.val.2) ∈ i.val) hs).mp z.val.val.property
  invFun j := ⟨⟨⟨(s,j.val),(belongs i color s x hx j.val).mpr j.property.1⟩,j.property.2.2⟩,
    Prod.ext rfl j.property.2.1⟩
  left_inv z := Subtype.ext (Subtype.ext (Subtype.ext
    (Prod.ext (congrArg Prod.fst z.property).symm rfl)))
  right_inv _ := rfl

theorem original_label (hx : x ∈ sourceBand p (piece color i) s)
    (z : Fibre (location g q i) (s,v)) :
    (slot_labels g q i color s v x hx z).val = z.val.val.val.2 := rfl

end
end Erdos366.GraphLift
