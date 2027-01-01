import CM11Small
import CM11Saturate
namespace Erdos366.SplitDigits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
open scoped Classical
open Set Filter NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.BatchGate Erdos366.DigitPrice
attribute [local instance] Erdos366.Columns.library_profiles
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {Ω : World Z.series} {I : Sector}
local notation "p" => v.resPrime.val

/-- The place used to define the labels of the very same scaled model. -/
def over (v : FinPlace E) : PPlace E v.resPrime.val := ⟨v,rfl⟩

/-- Read a residue label from an enlarged conjugate. No observation of
the label or of its error term above the floor is assumed. -/
theorem recover {A : Type} [Fintype A] {x : Ω.Val (fun _ => A)}
    (tx : Ω.Typed I x) (fx : Ω.At 0 x)
    (sp : Split E p) (hk : 0 ≤ κ) {D : Set ℝ} {t : ℝ}
    (hd : IsBand D) (hc : Covers p D)
    (low : ∀ r ∈ D, r * t ≤ κ * Real.log p)
    (g : Gal(E/ℚ)) (b : A → 𝓞 E)
    (hx : Z.RealizesProfile Ω (.full I) (rise 0 t D)
      (fun i w => RingOfIntegers.mapRingHom g.toRingHom (b (x i w)))) :
    Ω.At (up t) (fun i w => coord sp (over v) g (b (x i w))) := by
  let a (z : A) := coord sp (over v) g (b z)
  let y (z : A) := RingOfIntegers.mapRingHom g.toRingHom (b z)
  let e (z : A) := y z - (a z).val
  have he (z : A) : e z ∈ v.asIdeal :=
    (label sp (over v) g (b z) (a z).val (ZMod.val_lt _)).mp rfl
  have hs : ∀ r, 0 < r → r * rise 0 t D r ≤ κ * Real.log p := by
    have h0 := mul_nonneg hk (Real.log_nonneg
      (show (1:ℝ) ≤ p from by exact_mod_cast v.resPrime.prop.one_lt.le))
    intro r hr
    by_cases hr' : r ∈ D
    · rw [rise_of_mem _ _ hr',mul_max_of_nonneg _ _ hr.le,mul_zero]
      exact max_le h0 (low r hr')
    · rw [rise_of_notMem _ _ hr',mul_zero]
      exact h0
  have h := hx.sub (small_error tx fx sp hk (hd.window_rise 0 t).toRadial hs e he)
  have hl : Z.RealizesProfile Ω (.full I) (rise 0 t D)
      (fun i w => ((a (x i w)).val : 𝓞 E)) := by
    apply h.congr
    refine Eventually.of_forall fun i => funext fun w => ?_
    exact sub_sub_cancel (y (x i w)) ((a (x i w)).val : 𝓞 E)
  have hw := hl.has
  rw [Z.view_full] at hw
  refine period_tap (I := I) hd hc (fun i w => a (x i w)) ?_
  simpa only [map_natCast] using! hw

end
end Erdos366.SplitDigits
