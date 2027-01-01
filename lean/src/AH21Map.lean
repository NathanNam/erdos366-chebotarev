import Q18Product

namespace Erdos366.GraphLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open scoped Classical
open Erdos366.Flag
variable {E V W ι : Type} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] (J : V →ₗ[E] W) (q : ι → ℕ) (b c : ι → V)

theorem image_level (l : ℕ) :
    level E q l (J ∘ b) = Submodule.map J (level E q l b) := by
  rw [level,level,Submodule.map_span]
  exact congrArg (Submodule.span E)
    (Set.range_comp J (fun j : Active q l => b j.val))

theorem image_moves (hj : Function.Injective J) (h : Moves E q b c) :
    Moves E q (J ∘ b) (J ∘ c) := by
  have hk := LinearMap.ker_eq_bot.mpr hj
  refine ⟨h.1.map' J hk,h.2.1.map' J hk,fun l => ?_⟩
  rw [image_level,image_level,h.2.2 l]

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem image_coeff (l : ℕ) (M : Matrix (Active q l) (Active q l) E)
    (h : Coeff q l b c M) : Coeff q l (J ∘ b) (J ∘ c) M := by
  intro i
  simpa only [map_sum,map_smul,Function.comp_apply] using congrArg J (h i)

omit [DecidableEq ι] in
theorem image_change (hj : Function.Injective J) (h : Moves E q b c) (l : ℕ) :
    Flag.change E q l (J ∘ b) (J ∘ c) = Flag.change E q l b c := by
  have a := image_moves J q b c hj h
  exact coeff_unique q l _ _ a.1 (change_spec _ _ _ _ (a.2.2 l))
    (image_coeff J q b c l _ (change_spec _ _ _ _ (h.2.2 l)))

theorem image_product (hj : Function.Injective J) (h : Moves E q b c) :
    multDet E q (J ∘ b) (J ∘ c) = multDet E q b c := by
  simp only [multDet,image_change J q b c hj h]

end
end Erdos366.GraphLift
