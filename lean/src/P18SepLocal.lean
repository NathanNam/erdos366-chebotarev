import P18SepRep
import S14OC

/-! Prime-local form of the separating-column argument for shifted rows. -/
namespace Erdos366.Layer
open NumberField Global366 OAI.NumberTheory.Beal.Jets Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {E : Type} [Field E] [NumberField E] {m : ℕ} {ι : Type} {p : Nat.Primes}

/-- The other rows vanish identically in the tensor ring, while
the requested row survives evaluation at the chosen slot. -/
theorem separate_local (b : ι → Fin m → E) (hb : LinearIndependent E b)
    (a : ι → Fin m → (prism p).R E) (ha : ∀ h j, Represents p (b h j) (a h j))
    (i : ι) (s : ℤ) (g : Fontaine.Branch p E) :
    ∃ v : Fin m → (prism p).R E, integralEval s g (∑ j, a i j * v j) ≠ 0 ∧
      ∀ h, h ≠ i → (∑ j, a h j * v j) = 0 := by
  obtain ⟨v, hi, hv⟩ := separate_field b hb i
  let w := fun j => (prism p).const E (v j)
  have rep (h : ι) : Represents p (∑ j, b h j * (v j : E)) (∑ j, a h j * w j) :=
    Represents.sum fun j => (ha h j).mul_const (v j)
  refine ⟨w, fun he => ?_, fun h hh => (rep h).zero (hv h hh)⟩
  exact (rep i).nonzero hi s g (congrArg Subtype.val he)

end
end Erdos366.Layer
