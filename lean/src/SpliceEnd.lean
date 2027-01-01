import SplicePlan

/-! One symmetric block, with a mask for the labels in its component.
For the all-label Plan give the determinant statement in the original
active coordinates, including every scalar left over from the schedule. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
open Interlace GainLink.Packet
set_option maxHeartbeats 5000000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}

namespace Net

def component (x y c d : K) (n J : ℕ) (order : Listing (Aut K)) (inside : Aut K → Prop) :=
  matrix n (profile inside) label x y c d (schedule order n J J)

theorem component_valid (hd : x*d-y*c=1) (he : Even n) (hj : 0 < J)
    (order : Listing (Aut K)) (inside : Aut K → Prop) :
    (component x y c d n J order inside).Valid (profile inside) label x y c d
      (goal (profile inside) n) :=
  all_events hd (profile inside) label order hj he

private theorem det_unit {I : Type} [Fintype I] [d : DecidableEq I]
    {B : Matrix I I ℂ} (h : Built B) : ‖B.det‖ = 1 := by
  have hb := h.norm_det
  rw [det_change _ d] at hb
  exact hb

theorem full_volume {A : System K n} (h : works x y c d A)
    (g : Aut K) (u : ℝ) (hu : 0 < u) (σ : K →+* ℂ) (k : ℕ) :
    let q := fun i => A.raw i g u
    let o := finalOrders A.scalars n g u
    Nonempty (Active o k ≃ Active q k) ∧
      ∀ e : Active o k ≃ Active q k,
        ‖((Component.minor (atLevel q A.X.row k) e
          (fun j => readAt x y c d g j.val)).map σ).det‖ = 1 := by
  obtain ⟨D⟩ := witness h g u hu σ
  exact ⟨⟨D.activeEquiv k⟩,fun e => det_unit (D.minor k e)⟩

end Net
end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms Net.component_valid
#print axioms Net.full_volume
