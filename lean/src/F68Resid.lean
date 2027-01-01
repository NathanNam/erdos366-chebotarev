import F68ResidChoice
import S14Contact
import A64Witness

namespace Erdos366.Frob
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 80000

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith NumberField
open OAI.NumberTheory.Beal.Jets
open Erdos366.Sep Erdos366.Action Erdos366.Jets
variable {K E : Type} [Field K] [NumberField K] {v : FinPlace K}
variable [Field E] [NumberField E] [IsGalois ℚ E]
local notation "p" => v.resPrime.val

/- Iteration starts with the integer g(b), so the new label is σ^r * g.
The input b itself is unchanged. -/
omit [IsGalois ℚ E] in
theorem frob_close (ι : E →+* ℂ_[v.resPrime]) (σ g : Gal(E/ℚ))
    (hσ : IsArithFrobAt ℤ σ (PPlace.ofHom v.resPrime ι).val.asIdeal) (r : ℕ) :
    Close (branchOf (v := v) ι g) (branchOf (v := v) ι (σ^r * g)) r := by
  intro b
  let w := PPlace.ofHom v.resPrime ι
  have ha := arith_mod w.val σ hσ r (g • b)
  rw [w.property] at ha
  have he := (w.val.abv_lt_one_iff _).mpr ha
  rw [PPlace.abv_ofHom, RingOfIntegers.coe_eq_algebraMap,
    map_sub (algebraMap (𝓞 E) E), map_pow (algebraMap (𝓞 E) E), map_sub ι, map_pow ι] at he
  exact he

theorem frob_contact (ι : E →+* ℂ_[v.resPrime]) (σ g : Gal(E/ℚ))
    (hσ : IsArithFrobAt ℤ σ (PPlace.ofHom v.resPrime ι).val.asIdeal)
    {r : ℕ} (hr : 1 ≤ r) :
    contact 0 (branchOf (v := v) ι g) (r:ℤ) (branchOf (v := v) ι (σ^r * g)) =
      (p:ℝ)^(-(r:ℤ)) * (Real.log p / (PPlace.ofHom v.resPrime ι).val.e) :=
  (contact_cases _ _ (PPlace.ofHom v.resPrime ι) (d := r) (zero_add (r:ℤ)).symm).2.2
    (frob_close (v := v) ι σ g hσ r) (Nat.ne_of_gt hr)

theorem frob_contact_at (ι : E →+* ℂ_[v.resPrime]) (σ g : Gal(E/ℚ))
    (w : PPlace E v.resPrime) (hw : PPlace.ofHom v.resPrime ι = w)
    (hσ : IsArithFrobAt ℤ σ w.val.asIdeal) {r : ℕ} (hr : 1 ≤ r) :
    contact 0 (branchOf (v := v) ι g) (r:ℤ) (branchOf (v := v) ι (σ^r * g)) =
      (p:ℝ)^(-(r:ℤ)) * (Real.log p / w.val.e) := by
  subst w
  exact frob_contact (v := v) ι σ g hσ hr

end
end Erdos366.Frob
