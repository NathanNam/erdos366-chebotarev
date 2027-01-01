import AL21Data

namespace Erdos366.SourceLists
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.TwoBlocks Erdos366.ManyBlocks
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.GraphLift Erdos366.Cells Erdos366.Bands
open Set MeasureTheory
variable {p : Nat.Primes} {E ι β γ : Type} [Field E] {k m n : ℕ}

theorem level_equiv {J : Type} (e : ι ≃ J) (u : J → ℕ) (c : J → Fin m → E) (l : ℕ) :
    level E (u ∘ e) l (c ∘ e) = level E u l c := by
  unfold level
  congr 1
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨⟨e j.val,j.property⟩,rfl⟩
  · rintro ⟨j,rfl⟩
    refine ⟨⟨e.symm j.val,by simpa using j.property⟩,?_⟩
    simp

variable {A : Family p β} (P : Plan k m) (g : β → Fontaine.Branch p E) (q : β → ℕ)
  (pos : β → Fin n) (D : Fin n → Fin m → 𝓞 E) (F : Data p E m)

variable (i : Cell A false γ) (u : ℝ)
  (t : Layer.Slot p E)

/-- Even if this color is not used, its pattern is realized. Change the color
function to the cell's constant color to apply the old equivalence. -/
def sampled (hu : u ∈ Cells.base p) (hp : pattern A u = i.val) :
    Fibre (location g q i) t ≃ Original A g q ((p.val:ℝ)^t.1*u) t.2 :=
  slot_labels g q i (fun _ => i.color) t.1 t.2 _ ⟨u,⟨⟨hu,hp⟩,rfl⟩,rfl⟩

theorem at_sample (hu : u ∈ Cells.base p) (hp : pattern A u = i.val)
    (h : Conditions P g q pos D F A) :
    LinearIndependent E (rowsAt (location g q i) t (outer q pos D i)) ∧
    (∀ l : ℕ, 0 < l → level E (localQ (location g q i) t (countAt q i)) l
      (rowsAt (location g q i) t (outer q pos D i)) =
        level E (orders (readList F u t)) l (coeffs (readList F u t))) := by
  let x := (p.val:ℝ)^t.1 * u
  have hx : 0 < x := mul_pos (zpow_pos (by exact_mod_cast p.property.pos) _)
    (zero_lt_one.trans_le hu.1)
  have H := h t.2 x hx
  let e := sampled g q i u t hu hp
  refine ⟨H.1.comp e e.injective,fun l hl => ?_⟩
  exact (level_equiv e (oldOrder g q A x t.2) (before g q pos D A x t.2) l).trans
    (H.2.2.2.1 l hl)

end
end Erdos366.SourceLists

