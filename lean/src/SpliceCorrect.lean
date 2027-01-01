import SpliceScale

/-! One log weight per auxiliary coordinate and infinite place,
simultaneously for all observing labels, positive frequencies and cuts.
The complex coefficients below are chosen before the observer is known. -/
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
open GainLink NumberField

namespace Net
variable {A : Net K Z n}
def costAt (x y : K) (v : InfinitePlace K) (g : Aut K) :=
  SymBlock.placeLog (g.symm x) (g.symm y) v

def UnitCuts (A : Net K Z n) (x y c d : K) (p : Z → Spec) (cl : Z → Aut K)
    (w : State Z n) (Y : (K →ₐ[ℚ] ℂ) → Matrix (Coord n A.S) (Coord n A.S) ℂ) :=
  ∀ (τ : K →ₐ[ℚ] ℂ) (z : Z) (k : ℕ),
    Nonempty (Active (A.outgoing w z) k ≃ Active (A.incoming p z) k) ∧
    ∀ e : Active (A.outgoing w z) k ≃ Active (A.incoming p z) k,
      Built ((observer (Y τ) x y c d (cl z) τ).submatrix
        (fun i => (e i).val) (fun j : Active (A.outgoing w z) k => j.val))

theorem corrected (h : A.Valid p cl x y c d w)
    (hb : ∀ v, A.Balanced p cl (costAt x y v) w) :
    ∃ r : InfinitePlace K → A.S → ℝ, A.UnitCuts x y c d p cl w
      (fun τ => rescale A.X τ (r (InfinitePlace.mk τ.toRingHom))) := by
  unfold Balanced at hb
  choose r hr using hb
  refine ⟨r,fun τ z k => ?_⟩
  let v := InfinitePlace.mk τ.toRingHom
  let a := coordsPrice n (r v) 0
  let b := coordsPrice n (r v) (archLog ((cl z).symm x) ((cl z).symm y) τ)
  obtain ⟨D⟩ := h.guide z τ.toRingHom
  refine ⟨⟨D.activeEquiv k⟩,fun e => ?_⟩
  have hsum : (∑ i, a (e i).val) =
      ∑ j : Active (A.outgoing w z) k, b j.val := by
    rw [Equiv.sum_comp e (fun i => a i.val),active_sum,active_sum]
    have hh := hr v z k
    unfold costAt at hh
    rw [SymBlock.placeLog_eq] at hh
    exact hh
  have hadj := adjusted _ (D.minor k e) (fun i => a (e i).val) (fun j => b j.val) hsum
  refine Eq.mpr (congrArg Built ?_) hadj
  ext i j
  exact rescale_entry _ _ _ _ _ _ _ _ _ _

theorem calibrated (hd : x*d-y*c=1) (p : Z → Spec) (cl : Z → Aut K)
    (d₀ : Listing (Aut K)) (hj : 0 < J) (he : Even n) :
    let A := matrix n p cl x y c d (schedule d₀ n J J)
    ∃ r : InfinitePlace K → A.S → ℝ, A.UnitCuts x y c d p cl (goal p n)
      (fun τ => rescale A.X τ (r (InfinitePlace.mk τ.toRingHom))) :=
  corrected (all_events hd p cl d₀ hj he)
    (fun v => balanced_matrix x y c d p cl (costAt x y v) d₀ hj he)

end Net
end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms Net.corrected
#print axioms Net.calibrated
