import CarryStack
import CutoffResidue

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {G : Type} {H : Mesh}

variable {M : ℕ} {T : Slots K M} {X : ℕ → ℝ}
  {P S L I J : Type} [Fintype P] [Fintype S] [Fintype L] [Fintype I] [Fintype J]
  {x y : K} {j k n : ℕ}

/-- Residue lines need a small compact part and a fixed sum of carries.
All stacks may be padded with empty indicators. The constants A,p,U
must be chosen before the interpolation count k. -/
theorem residue_from_stacks (h : NullPairs T) (D : ℕ → Inputs x y P S L n)
    (hx : Tendsto X atTop atTop) (hX : ∀ l, 192 ≤ X l)
    (h0 : ∀ l, (D l).mesh.z 0 = 1) (h1 : ∀ l, (D l).mesh.z (D l).mesh.N = X l)
    (s : S → J → Bits K) (v : S → I → Option (Pulse M))
    (hs : ∀ l a i, (D l).mesh.Step (bit (s a i).val))
    (hv : ∀ l a i, (D l).mesh.Step (T.fill (v a i) (X l)))
    (heq : ∀ l a, (D l).scalar a = stack (s a) + ∑ i, T.fill (v a i) (X l))
    {A p U : ℝ} (hA : 0 ≤ A)
    (hb : ∀ b : J → Bits K, grid.value (stack b) ≤ A * (Fintype.card J:ℝ)^2)
    (hn : 0 < n) (hk : 0 < k)
    (hcount : (Fintype.card S:ℝ) ≤ p * Module.finrank ℚ K * j * ((n:ℝ)+1) * k)
    (hsize : (Fintype.card J:ℝ) ≤ U*(1+(n:ℝ)/k)) :
    Under (fun l => residue (D l).build.data (Module.finrank ℚ K) (fieldDisc K))
      (residueRate (p*(A*U^2)) j k n) (cubic K n) := by
  apply residue_under D (fun a => grid.value (stack (s a))) (by positivity) hn hk hcount
  · intro a
    simp only [heq]
    exact stack_limit h hx hX h0 h1 (v a) (fun l => hv l a) (s a) (fun l => hs l a)
  · intro a
    apply (hb (s a)).trans
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsize _) hA

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms residue_from_stacks
