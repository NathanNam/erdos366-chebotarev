import CM11Label
import CM11Product
namespace Erdos366.SplitDigits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.BatchGate Erdos366.DigitPrice
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]

variable {v : PPlace E p} {s : Finset Gal(E/ℚ)} {m : Multiplier E}

/-- The product reduction has exactly the required kernel, even when s is empty. -/
theorem same (sp : Split E p) (gen : Generates v s m) (x y : 𝓞 E) :
    reduce m x = reduce m y ↔ ∀ g ∈ s, coord sp v g x = coord sp v g y := by
  rw [reduce, Ideal.Quotient.eq, kernel sp gen]
  simp only [← coord_zero sp, map_sub, sub_eq_zero]

def encode (sp : Split E p) (gen : Generates v s m) :
    Residue m →+* (↥s → ZMod p) :=
  Ideal.Quotient.lift _ (RingHom.pi fun g : ↥s => coord sp v g.val) (by
    intro x hx
    funext g
    exact (coord_zero sp v g.val x).mpr ((kernel sp gen x).mp hx g.val g.property))

/-- All tuples of labels occur exactly once. -/
def crt (sp : Split E p) (gen : Generates v s m) :
    Residue m ≃+* (↥s → ZMod p) := by
  apply RingEquiv.ofBijective (encode sp gen)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,?_⟩
  · intro x y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    intro h
    exact (same sp gen a b).mpr fun g hg => congrFun h ⟨g,hg⟩
  · rw [size sp gen,Fintype.card_fun,ZMod.card,Fintype.card_coe]

theorem crt_apply (sp : Split E p) (gen : Generates v s m) (x : 𝓞 E) (g : ↥s) :
    crt sp gen (reduce m x) g = coord sp v g.val x := rfl

theorem decode (sp : Split E p) (gen : Generates v s m) {b : ℕ}
    (L : Set (Fin b → 𝓞 E)) (x : ↥L × (Fin b → Residue m)) (j : Fin b) :
    (crt sp gen).symm (fun g => coord sp v g.val (affine m L x j)) = x.2 j := by
  apply (crt sp gen).injective
  rw [RingEquiv.apply_symm_apply,← affine_residue m L x j]
  rfl

end
end Erdos366.SplitDigits
