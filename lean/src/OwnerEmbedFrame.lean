import OwnerEnd

/-! Under each embedding the physical row is followed by the hexagonal
substitution. The physical projection is preceded by its inverse. -/

namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Net
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Ortho

theorem mapped_mono (x y c d : K) (g : Aut K) (τ : K →ₐ[ℚ] ℂ) (i j : Fin (n+1)) :
    τ (mono n x y c d g i j) =
      powerMatrix n (τ (g.symm x)) (τ (g.symm y)) (τ (g.symm c)) (τ (g.symm d)) i j :=
  entry_map τ.toRingHom _ _ _ _ _ _ _

theorem hex_right (n : ℕ) (X Y C D : ℂ) :
    powerMatrix n X Y C D * powerMatrix n (hexA 1 0) (hexB 0) (hexA 0 1) (hexB 1) =
      powerMatrix n (hexA X Y) (hexB Y) (hexA C D) (hexB D) := by
  rw [powerMatrix_mul]
  congr 1 <;> simp only [hexA,hexB] <;> ring

theorem hex_left (n : ℕ) (X Y C D : ℂ) :
    hexInv n * powerMatrix n D (-Y) (-C) X =
      powerMatrix n (hexB D) (-(hexB Y)) (-(hexA C D)) (hexA X Y) := by
  rw [hexInv,powerMatrix_mul]
  congr 1 <;> simp only [hexA,hexB] <;> ring

variable {A : Net K Z n} {r : InfinitePlace K → A.S → ℝ}

theorem mapped_price (s : A.S) (g : Aut K) (i : Fin (n+1))
    (hp : ∀ u, r u s = gs n (costAt x y u g) i.val) (τ : K →ₐ[ℚ] ℂ) :
    r (InfinitePlace.mk τ.toRingHom) s =
      gs n (Real.log (hexNorm (τ (g.symm x)) (τ (g.symm y)))) i.val := by
  rw [hp,costAt,SymBlock.placeLog_eq]
  rfl

theorem row_entry (A : Net K Z n) (r : InfinitePlace K → A.S → ℝ) (τ : K →ₐ[ℚ] ℂ)
    (s : A.S) (j : Fin (n+1)) :
    limitRows A r τ (.inr s) (.inl j) =
      (Real.exp (-r (InfinitePlace.mk τ.toRingHom) s) : ℂ) * τ (A.X (.inr s) (.inl j)) := by
  simp only [limitRows,scaled,Matrix.of_apply,coordsPrice,extras,Sum.elim_inl,Sum.elim_inr,
    Real.exp_zero,Complex.ofReal_one,mul_one]
  erw [scalar_entry_fixed A s (.inl j)]

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms mapped_mono
#print axioms hex_right
#print axioms hex_left
#print axioms mapped_price
#print axioms row_entry
