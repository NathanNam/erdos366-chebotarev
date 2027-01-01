import X19Literal

namespace Erdos366.Diagonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage
open Erdos366.FrameCost Erdos366.Drop Filter

variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes} {m n : ℕ}
variable {ι : Type} {u : Ultrafilter ι} {X : ι → Type} [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R]

theorem rep_integer (B : Coeff u R X) (z : ℤ) :
    ∀ᶠ i in u, B.rep (z : R) i = (z : X i) := by
  induction z using Int.induction_on with
  | zero => simpa using B.zero
  | succ k ih =>
    filter_upwards [ih,B.one,B.add (k:R) 1] with i hk ho ha
    simp only [Int.cast_add,Int.cast_one,Int.cast_natCast] at *
    rw [ha,hk,ho]
  | pred k ih =>
    filter_upwards [ih,B.one,B.add (-(k:R)-1) 1] with i hk ho ha
    simp only [Int.cast_sub,Int.cast_one,Int.cast_neg,Int.cast_natCast,sub_add_cancel] at *
    rw [hk,ho] at ha
    exact eq_sub_of_add_eq ha.symm

/-- A representative need not be a homomorphism at any individual
index. Nevertheless one common large set works for all input vectors. -/
theorem literal_action (B : Coeff u (prism p).A X) (D : Matrix (Fin n) (Fin m) (𝓞 E))
    (f : Col ((prism p).R E) m →ₗ[(prism p).R E] Col ((prism p).R E) n)
    (hf : ∀ v, f v = (D.map ((prism p).const E)).mulVec v) :
    ∀ᶠ i in u, ∀ v : Fin m → Over E (X i),
      actM B (flatten (integral p E m) (integral p E n) f) i (unpack v) =
        unpack ((D.map Over.r).mulVec v) := by
  rw [flatten_literal D f hf]
  filter_upwards [eventually_all.mpr (fun j => eventually_all.mpr
    (fun k => rep_integer B (blocks D j k)))] with i hi v
  rw [← blocks_apply]
  funext j
  exact Finset.sum_congr rfl fun k _ => congrArg (· * unpack v k) (hi j k)

end
end Erdos366.Diagonal
