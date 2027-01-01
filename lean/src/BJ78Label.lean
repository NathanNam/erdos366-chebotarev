import BI78Finish

namespace Erdos366.BinaryGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

open Erdos366.RawPacket Erdos366.DigitMotion
variable (F : Type) [Field F] [Fintype F] (n : ℕ) (B C : Sector)

def sectorOf (B C : Sector) (b : Bool) := if b then C else B

abbrev Letter (F : Type) (n : ℕ) := Unit → Vec n F

def unpair (F : Type) (n : ℕ) : (Bool → Letter F n) ≃ (Vec n F × Vec n F) where
  toFun z := (z false (),z true ())
  invFun x b _ := if b then x.2 else x.1
  left_inv z := by funext b a; cases b <;> rfl
  right_inv _ := rfl

theorem label_iso (T : Series u) :
    ((factor T B n F).prod (factor T C n F)).Iso
      (warm T (sectorOf B C) (fun _ : Unit => F) (fun _ _ => n) |(0:ℝ)| 0)
      (fun _ => unpair F n) := by
  unfold warm factor
  rw [abs_zero,up_zero,show (fun _ : α => (0 : Plane)) = 0 from rfl,
    Ctx.shift_zero,base_motion,← Ctx.base_prod]
  refine ⟨.of_forall fun _ I x y => ?_,.of_forall fun _ => ?_⟩
  · change (∀ b v j, sectorOf B C b ≤ I → x b v j = y b v j) ↔
      (B ≤ I → x false () = y false ()) ∧ (C ≤ I → x true () = y true ())
    constructor
    · exact fun q => ⟨fun h => funext fun j => q false () j h,
        fun h => funext fun j => q true () j h⟩
    · rintro ⟨l,r⟩ b v j e
      cases b
      · exact congrFun (l e) j
      · exact congrFun (r e) j
  · rw [Ctx.base_b,Ctx.base_b,Body.comap_tap]
    exact le_antisymm (Body.tap_mono _ _ fun _ _ h => (unpair F n).injective h)
      (Body.tap_mono _ _ fun _ _ h => congrArg (unpair F n) h)

end
end Erdos366.BinaryGate
