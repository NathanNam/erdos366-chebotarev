import VolFactor
import VolScalar
import VolAway

/-! Connect the concrete two-line changes and off-class shears to
the rules for building a normalized complex level matrix. -/
namespace Global366.SlotEnergy.Component.Volume
open TwoLines Matrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000

variable {I J : Type} [Fintype I] [Fintype J]

theorem Built.lower [LinearOrder I] (A : Matrix I I ℂ) (ht : A.IsLowerTriangular)
    (hu : ∀ i, ‖A i i‖ = 1) : Built A := by
  let _ : LinearOrder I := inferInstanceAs (LinearOrder Iᵒᵈ)
  exact .upper A (fun _ _ h => ht h) hu

theorem two_line (m : Move) (a b k : ℕ) : Built (inputMinor ℂ m a b k) := by
  obtain ⟨ht,hu⟩ := change_upper ℂ m a b k
  have h : Built (matchingChange ℂ m a b k) := by
    apply Built.upper _ ht
    intro i
    have hs := congrArg (fun z : ℂ => ‖z‖) (hu i)
    rw [norm_pow,norm_one] at hs
    nlinarith [norm_nonneg (matchingChange ℂ m a b k i i)]
  apply Built.cancel h
  rw [factor]
  obtain ⟨hl,hd⟩ := output_lower ℂ m a b k
  exact .lower _ hl (fun i => by rw [hd,norm_one])

theorem Built.upShear (C : Matrix I J ℂ) : Built (fromBlocks 1 C 0 1) := by
  have h := (Built.shear C).reorder (Equiv.sumComm J I) (Equiv.sumComm J I)
  have he : (fromBlocks 1 0 C 1).reindex (Equiv.sumComm J I) (Equiv.sumComm J I) =
      (fromBlocks 1 C 0 1 : Matrix (I ⊕ J) (I ⊕ J) ℂ) := by
    ext i j
    cases i <;> cases j <;> rfl
  rwa [he] at h

open Away Submodule in
theorem away_change {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W] {a : I → V} {b : J → W}
    (ha : LinearIndependent ℂ a) (hb : LinearIndependent ℂ b)
    (F : V →ₗ[ℂ] W) (hf : ∀ i, F (a i) ∈ span ℂ (Set.range b))
    (D : RowBasis ℂ (shearRows a b F) (pureRows a b)) : Built D.change := by
  obtain ⟨C,hC⟩ := shear_change ha hb F hf D
  rw [hC]
  exact Built.upShear C

end
end Global366.SlotEnergy.Component.Volume
#print axioms Global366.SlotEnergy.Component.Volume.two_line
#print axioms Global366.SlotEnergy.Component.Volume.away_change
