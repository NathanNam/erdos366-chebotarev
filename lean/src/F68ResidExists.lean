import F68Resid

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

omit [IsGalois ℚ E] in
theorem embedding_at (w : PPlace E v.resPrime) :
    ∃ ι : E →+* ℂ_[v.resPrime], PPlace.ofHom v.resPrime ι = w :=
  let f := (w.extensionEquiv ℂ_[v.resPrime]).symm IsAlgClosed.lift
  ⟨f.val,f.property⟩

/-- A single embedding and arithmetic Frobenius at the prescribed prime
realize the claimed contact simultaneously for every label and positive iterate. -/
theorem exists_contact (w : PPlace E v.resPrime) :
    ∃ (ι : E →+* ℂ_[v.resPrime]) (σ : Gal(E/ℚ)),
      PPlace.ofHom v.resPrime ι = w ∧ IsArithFrobAt ℤ σ w.val.asIdeal ∧
      ∀ (g : Gal(E/ℚ)) (r : ℕ), 1 ≤ r →
        contact 0 (branchOf (v := v) ι g) (r:ℤ) (branchOf (v := v) ι (σ^r * g)) =
          (p:ℝ)^(-(r:ℤ)) * (Real.log p / w.val.e) := by
  obtain ⟨ι,hι⟩ := embedding_at (v := v) w
  exact ⟨ι,frob w.val,hι,arith_chosen _,fun g _ hr =>
    frob_contact_at (v := v) ι _ g w hι (arith_chosen _) hr⟩

end
end Erdos366.Frob
