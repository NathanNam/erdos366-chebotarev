import SK148Range
import F68Source
import F68ResidChoice
import AB20Local
import Mathlib.NumberTheory.NumberField.Discriminant.Different

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Rho Erdos366.SplitDigits

/-- A simultaneous root and precision for any finite order, lower
precision requirement and energy budget. -/
theorem ceiling211 (p : Nat.Primes) (Q C : ℕ) (H : ℝ) :
    ∃ N r s : ℕ, 1 ≤ N ∧ Q+N-1 ≤ r ∧ C ≤ r ∧ r < s ∧
      H ≤ Erdos366.Rho.top p N r s := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have hl := Real.log_pos hp
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (H / Real.log p.val))
  have hN₀ : 0 < N := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hN : 0 < (N:ℝ))
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (N:ℝ) hp
  let r := Q+N+C
  let s := r+(e+1)
  have hbig : (N:ℝ) ≤ (p.val:ℝ)^(s-r) := by
    simp only [s,Nat.add_sub_cancel_left]
    exact he.le.trans (pow_le_pow_right₀ hp.le (Nat.le_succ _))
  refine ⟨N,r,s,hN₀,by unfold r; omega,Nat.le_add_left _ _,by unfold s; omega,?_⟩
  rw [Erdos366.Rho.top,min_eq_left hbig]
  exact (div_le_iff₀ hl).mp ((le_max_right _ _).trans hN.le)

/- The branch used in the marker jet reads the specified place. -/
omit [IsGalois ℚ E] in
theorem incl211 (v : FinPlace E) :
    PPlace.ofHom v.resPrime (incl v) = (⟨v,rfl⟩ : PPlace E v.resPrime) := by
  apply (PPlace.ofHom_eq_iff _ _).mpr
  intro t
  change ‖algebraMap (PadicAlgCl v.resPrime.val) ℂ_[v.resPrime] (v.embedding t)‖ = v.abv t
  rw [norm_algebraMap',v.norm_embedding]

/- A unit discriminant suffices for the unramified transfer. -/
omit [IsGalois ℚ E] in
theorem simple211 {v : FinPlace E} (hv : v.abv (discr E) = 1) : v.e = 1 := by
  have h : ¬(v.resPrime.val : ℤ) ∣ discr E := by
    rw [← v.intCast_mem, ← v.abv_eq_one_iff]
    simpa using hv
  exact ((not_dvd_discr_iff_isUnramifiedIn E (𝓞 E)
    (Nat.prime_iff_prime_int.mp v.resPrime.property)).mp h).ramificationIdx_eq_one
      ⟨v.under_int.symm⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ceiling211
#print axioms Erdos366.Skeleton.Neutral.incl211
#print axioms Erdos366.Skeleton.Neutral.simple211
