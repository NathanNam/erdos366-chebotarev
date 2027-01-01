import W19Basis

namespace Erdos366.FrameCost
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage
variable {p : Nat.Primes} {E : Type} [Field E] {ι κ : Type} {m n : ℕ}
    [Fintype ι] [DecidableEq ι]
    (e : Col ((prism p).R E) m ≃ₗ[(prism p).A] (ι → (prism p).A))
    (d : Col ((prism p).R E) n ≃ₗ[(prism p).A] (κ → (prism p).A))
    (f : Col ((prism p).R E) m →ₗ[(prism p).R E] Col ((prism p).R E) n)

/-- Matrix of the actual lifted map in two base-ring coordinate systems. -/
def flatten : Matrix κ ι (prism p).A :=
  LinearMap.toMatrix' (d.toLinearMap.comp ((f.restrictScalars (prism p).A).comp e.symm.toLinearMap))

theorem flatten_entry (i : κ) (j : ι) :
    flatten e d f i j = d (f (e.symm (Pi.single j 1))) i := by
  rw [flatten,LinearMap.toMatrix'_apply]
  rfl

theorem flatten_apply (y : Col ((prism p).R E) m) :
    (flatten e d f).mulVec (e y) = d (f y) := by
  rw [flatten,LinearMap.toMatrix'_mulVec]
  change d (f (e.symm (e y))) = d (f y)
  rw [e.symm_apply_apply]

variable (x : Tilt p) (L : ℕ)

theorem beta_matrix (y : Col ((prism p).R E) m) :
    beta x L d (project p E x L n (f y)) =
      Drop.redMatrix p x L (flatten e d f) (beta x L e (project p E x L m y)) := by
  rw [beta_red,beta_red,← Drop.red_mulVec,flatten_apply]

/-- Applies to the lower map on all reduced columns, with no choice of
a representative required in the conclusion. -/
theorem beta_matrix_all (g : cols p E x L m → cols p E x L n)
    (hg : ∀ y, g (project p E x L m y) = project p E x L n (f y))
    (y : cols p E x L m) :
    beta x L d (g y) = Drop.redMatrix p x L (flatten e d f) (beta x L e y) := by
  obtain ⟨v,rfl⟩ := (show Function.Surjective (project p E x L m) from FiniteImage.drop_surj _ _) y
  rw [hg,beta_matrix e]

end
end Erdos366.FrameCost
