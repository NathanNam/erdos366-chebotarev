import BlockFamily

/-! One simultaneous exchange on all n+1 coordinates. At this point
the basis of the tied block can be any nonsingular matrix. -/
namespace Global366.SlotEnergy.Component.SymBlock
open Chain Matrix Volume GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {K : Type} [Field K] {n t : ℕ} {up : Bool}
  (σ : K →+* ℂ) (sel : Mask n) (q : Orders n t)

private theorem right_det {A : Type} [Fintype A] [DecidableEq A]
    {H R : Matrix A A K} (hr : H * R = 1) :
    ∀ d : DecidableEq A, @Matrix.det _ d _ _ _ H ≠ 0 := by
  have h := congrArg Matrix.det hr
  rw [Matrix.det_mul,Matrix.det_one] at h
  have hn : H.det ≠ 0 := by
    intro he
    rw [he,zero_mul] at h
    exact zero_ne_one h
  intro d
  convert hn using 2

theorem block_result (H R : Matrix (Positions n t up) (Positions n t up) K)
    (hb : ∀ i j, block i ≠ block j → H i j = 0)
    (hr : H * R = 1) :
    let U := system K n t up sel * H
    (∀ k, LinearIndependent K (atLevel (incoming up q) U.row k)) ∧
    Adapted (priorities n (priority n t up)) U.row (incoming up q) H.row (outgoing up sel q) ∧
    (∀ k, Nonempty (Active (outgoing up sel q) k ≃ Active (incoming up q) k)) ∧
    ∀ k (e : Active (outgoing up sel q) k ≃ Active (incoming up q) k),
      Built (((U * R).submatrix (fun i => (e i).val)
        (fun i : Active (outgoing up sel q) k => i.val)).map σ) := by
  have he : (system K n t up sel * H) * R = system K n t up sel := by
    rw [Matrix.mul_assoc,hr,Matrix.mul_one]
  have hd := right_det hr
  let _ : LinearOrder (Positions n t up) := positionOrder n t up
  obtain ⟨D,ht⟩ := tied σ up sel q
  refine ⟨D.block_free (hd _) ,D.adapted_block ?_ ?_ (hd _),
    fun k => ⟨D.activeEquiv k⟩,?_⟩
  · intro i j h
    refine (ht i j h).trans ?_
    by_cases he : i = j <;> simp [he]
  · exact fun i j h => hb i j (ne_of_apply_ne (priority n t up) h)
  · intro k e
    rw [he]
    exact D.built_minor k e

end
end Global366.SlotEnergy.Component.SymBlock
#print axioms Global366.SlotEnergy.Component.SymBlock.block_result
