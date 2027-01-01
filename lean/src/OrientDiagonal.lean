import OrientDiagonalMove

/-! Right translation preserves the whole contact kernel. In particular, at equal shifts the discriminant charge is shared equally by every evaluating label. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} {N : ℕ} {i j : Fin N}

variable (v : PPlace K p.val)

theorem contact_move (F : Fontaine p) (s t : ℕ) (g h k : Aut K) :
    let P := Change.actual F K
    ‖P.ev (s,atBranch v (g*k)) (P.eta (t,atBranch v (h*k)))‖ =
      ‖P.ev (s,atBranch v g) (P.eta (t,atBranch v h))‖ := by
  apply le_antisymm (contact_move_le v F s t g h k)
  simpa only [mul_inv_cancel_right] using contact_move_le v F s t (g*k) (h*k) k⁻¹

omit [IsGalois ℚ K] in
theorem raw_order (P : Prism p K) (i j : Fin N) (a b : Fontaine.Branch p K) :
    fullRaw P i j a b = ord p (P.ev (i.val,a) (P.eta (j.val,b))) := by
  unfold fullRaw
  split
  · next h => obtain ⟨rfl,rfl⟩ := h; simp [ord]
  · rfl

theorem kernel_move (i j : Fin N) (g h k : Aut K) :
    fullKernel v i j (g*k) (h*k) = fullKernel v i j g h := by
  unfold fullKernel
  rw [raw_order,raw_order,ord,ord,contact_move v]

theorem same_row_mass (i j : Fin N) (g h : Aut K) :
    (∑ a, fullKernel v i j g a) = ∑ b, fullKernel v i j h b := by
  let k := g⁻¹*h
  rw [← Equiv.sum_comp (Equiv.mulRight k) (fullKernel v i j h)]
  apply sum_congr rfl
  intro a _
  have hx := kernel_move v i j g a k
  rw [show g*k = h from mul_inv_cancel_left g h] at hx
  exact hx.symm

theorem diagonal_mass (i : Fin N) (g : Aut K) :
    (∑ h, fullKernel v i i g h) =
      ord p (discr K : ℂ_[p]) / Module.finrank ℚ K := by
  have hp : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  apply (eq_div_iff hp).mpr
  rw [mul_comm,← fullKernel_diagonal_sum v i]
  calc
    _ = ∑ _a : Aut K, ∑ b, fullKernel v i i g b := by
      rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank]
    _ = _ := sum_congr rfl fun a _ => same_row_mass v i i g a

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms kernel_move
#print axioms same_row_mass
#print axioms diagonal_mass
