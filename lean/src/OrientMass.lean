import CarryShift
import EnergyWindowCore

/-! Exact mass of either ordered row of an unequal-shift contact. The
sum runs over all automorphism labels in the second slot. No condition
on the discriminant or on the auxiliary modulus is needed. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} {N : ℕ} {i j : Fin N}

omit [IsGalois ℚ K] in
theorem row_product (P : Prism p K) (hij : i ≠ j) (a : Fontaine.Branch p K) :
    (∑ b, fullRaw P i j a b) = ord p (P.ev (i.val,a) (P.xi j.val)) := by
  rw [P.xi_eq_prod,map_prod,order_product]
  · exact sum_congr rfl fun _ _ => ite_eq_right (fun he => hij he.1)
  · intro b _
    exact P.ev_eta_ne fun he => hij (Fin.ext (congrArg Prod.fst he))

theorem row_mass (v : PPlace K p.val) (hij : i ≠ j) (g : Aut K) :
    (∑ h, fullKernel v i j g h) =
      min 1 ((p.val:ℝ)^i.val / (p.val:ℝ)^j.val) := by
  unfold fullKernel
  rw [Equiv.sum_comp (atBranch v) (fullRaw (Change.actual (prism p) K) i j (atBranch v g)),
      row_product _ hij, ← actual_xi, actual_ev]
  have h := (fontaine_contact (prism p) hij).log_eq
  simp only [fontaineData,ite_eq_right hij] at h
  exact h

theorem low_mass (v : PPlace K p.val) (hij : i < j) (g : Aut K) :
    (∑ h, fullKernel v i j g h) = 1 / (p.val:ℝ)^(j.val-i.val) := by
  have hp := zero_lt_one.trans (Read366.pgt p)
  have hle : i.val ≤ j.val := (Fin.lt_def.mp hij).le
  have hpow := pow_le_pow_right₀ (Read366.pgt p).le hle
  rw [row_mass v hij.ne, min_eq_right ((div_le_one (pow_pos hp _)).mpr hpow),
    pow_sub₀ _ hp.ne' hle, ← div_eq_mul_inv, one_div, inv_div]

theorem high_mass (v : PPlace K p.val) (hij : i < j) (h : Aut K) :
    (∑ g, fullKernel v j i h g) = 1 := by
  have hp := zero_lt_one.trans (Read366.pgt p)
  have hle : i.val ≤ j.val := (Fin.lt_def.mp hij).le
  have hpow := pow_le_pow_right₀ (Read366.pgt p).le hle
  rw [row_mass v hij.ne', min_eq_left ((one_le_div (pow_pos hp _)).mpr hpow)]

theorem discounted_mass (v : PPlace K p.val) (hij : i < j) (g h : Aut K) :
    1 / (p.val:ℝ)^i.val * (∑ b, fullKernel v i j g b) = 1 / (p.val:ℝ)^j.val ∧
    1 / (p.val:ℝ)^j.val * (∑ a, fullKernel v j i h a) = 1 / (p.val:ℝ)^j.val := by
  rw [low_mass v hij,high_mass v hij,mul_one,div_mul_div_comm,one_mul,
    ← pow_add,Nat.add_sub_of_le (Fin.lt_def.mp hij).le]
  exact ⟨rfl,rfl⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms row_product
#print axioms row_mass
#print axioms low_mass
#print axioms high_mass
#print axioms discounted_mass
