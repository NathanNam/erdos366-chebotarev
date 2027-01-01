import BlockSlot
import BlockRescale

/-! Scalar comparisons in any prescribed monomial frame. The row
rescaling may vary with the approximant, independently of slot orders. -/
namespace Global366.SlotEnergy.Component.SymBlock
open Chain Matrix Volume GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {K : Type} [Field K] [NumberField K] {n t : ℕ} {up : Bool} {x y c d : K}

def frame (n t : ℕ) (up : Bool) (x y c d : K) (g : Aut K) :=
  monomials (Residue n t up) n x y c d g

def scaledRows (sel : Mask n) (x y c d : K) (g : Aut K) (r : Positions n t up → K) :=
  system K n t up sel * (diagonal r * frame n t up x y c d g)

omit [NumberField K] in
private theorem one_eq {I : Type} (d e : DecidableEq I) :
    @One.one (Matrix I I K) (@Matrix.one I K d _ _) =
    @One.one (Matrix I I K) (@Matrix.one I K e _ _) := by
  rw [Subsingleton.elim d e]

theorem frame_inv (n t : ℕ) (up : Bool) (g : Aut K) (hd : x*d-y*c=1) :
    frame n t up x y c d g * frame n t up d (-y) (-c) x g = 1 := by
  have h := invert_head (Residue n t up) n g hd
  refine h.trans ?_
  exact one_eq _ _

theorem scaled_slot (σ : K →+* ℂ) (g : Aut K) (hd : x*d-y*c=1)
    (sel : Mask n) (q : Orders n t) (r : Positions n t up → K) (hr : ∀ i, r i ≠ 0) :
    let U := scaledRows sel x y c d g r
    (∀ k, LinearIndependent K (atLevel (incoming up q) U.row k)) ∧
    Adapted (priorities n (priority n t up)) U.row (incoming up q)
      (frame n t up x y c d g).row (outgoing up sel q) := by
  let _ : LinearOrder (Positions n t up) := positionOrder n t up
  obtain ⟨D,ht⟩ := tied σ up sel q
  have hd' := monomial_nonzero (Residue n t up) n g hd
  have ha := D.rescaled_block (p:=priorities n (priority n t up))
    (H:=frame n t up x y c d g) (by
      intro i j he
      refine (ht i j he).trans ?_
      by_cases h : i=j <;> simp [h])
    (fun i j h => mono_other g i j (ne_of_apply_ne (priority n t up) h)) (hd' _) r hr
  have hf := D.rescaled_free (H:=frame n t up x y c d g) (hd' _) r hr
  dsimp only [scaledRows]
  convert And.intro hf ha using 3 <;> congr 6
  all_goals exact Subsingleton.elim _ _

end
end Global366.SlotEnergy.Component.SymBlock
open Global366.SlotEnergy.Component.SymBlock
#print axioms frame_inv
#print axioms scaled_slot
