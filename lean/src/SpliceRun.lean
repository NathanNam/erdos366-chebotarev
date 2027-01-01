import SpliceNet

/-! All rounds and every prefix of the interlaced schedule, in one matrix. -/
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

def extend (p : Z → Spec) (cl : Z → Aut K) (x y c d : K) :
    Net K Z n → State Z n → List (Event (Aut K)) → Net K Z n
  | A, _, [] => A
  | A, v, e::es =>
    extend p cl x y c d (A.add p cl x y c d v e) (e.advance p cl v) es

theorem extend_valid (hd : x*d-y*c=1) {A : Net K Z n}
    {L : List (Event (Aut K))} (hA : A.Valid p cl x y c d v) (hr : Runs p cl v L w) :
    (extend p cl x y c d A v L).Valid p cl x y c d w := by
  induction L generalizing A v with
  | nil =>
    rw [Runs] at hr
    subst w
    exact hA
  | cons e es ih =>
    rw [Runs] at hr
    rw [extend]
    exact ih (step hd hA hr.1) hr.2

def matrix (n : ℕ) (p : Z → Spec) (cl : Z → Aut K) (x y c d : K)
    (L : List (Event (Aut K))) :=
  extend p cl x y c d (beginNet K Z n) (start p n) L

theorem run_valid (hd : x*d-y*c=1) {L : List (Event (Aut K))}
    (hr : Runs p cl (start p n) L w) :
    (matrix n p cl x y c d L).Valid p cl x y c d w :=
  extend_valid hd (init p cl n hd) hr

theorem prefixes (hd : x*d-y*c=1) (p : Z → Spec) (cl : Z → Aut K)
    (d₀ : Listing (Aut K)) (hj : 0 < J) (he : Even n)
    {A B : List (Event (Aut K))} (hs : schedule d₀ n J J = A ++ B) :
    (matrix n p cl x y c d A).Valid p cl x y c d (run p cl (start p n) A) := by
  have hr := complete p cl d₀ hj he
  rw [hs] at hr
  exact run_valid hd hr.prefix_run

theorem all_events (hd : x*d-y*c=1) (p : Z → Spec) (cl : Z → Aut K)
    (d₀ : Listing (Aut K)) (hj : 0 < J) (he : Even n) :
    (matrix n p cl x y c d (schedule d₀ n J J)).Valid p cl x y c d (goal p n) :=
  run_valid hd (complete p cl d₀ hj he)

end Net
end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms Net.prefixes
#print axioms Net.all_events
