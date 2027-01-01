import J57ErrorGate
namespace Erdos366.Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Matrix
variable {n : Type}
variable {s s' a t v : n → ℂ} {c H h V δ E : ℝ}
variable {D : ℂ}

variable [Fintype n] [DecidableEq n]

/-- Spectral 4414–4420. One step with entrywise coefficient error δ.
The scalar bounds are uniform over assignments and phase points. -/
theorem error_step {B' B : Triple n ℂ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hd : ‖D‖ ≤ 1) (_hh : 0 ≤ H) (_he : 0 ≤ E)
    (hv : 0 ≤ V) (hc : 0 ≤ c) (hB : Bound B c) (hclose : Close B' B δ)
    (hV : Small v V) (hs : Small s H) (ha : Small a H) (ht : Small t H)
    (herr : Small (s' - s) E) :
    Small (act B' v D s' a t - act B v 0 s a t)
      ((V + 2 * (Fintype.card n : ℝ) * (c+1)) * E +
        3 * (Fintype.card n : ℝ) * H * (2*δ+c*‖D‖)) := by
  have hgate : 0 ≤ 2*δ + c*‖D‖ := by positivity
  have happ : 0 ≤ 2*(c+1) := by positivity
  have hE := small_action (A := (1-D) • B'.A) happ
    (fun k i => gate_size hd (hB k i).1 hδ1 (hclose k i).1) herr
  have hA := small_action (A := (1-D) • B'.A - B.A) hgate
    (fun k i => gate_entry hd (hB k i).1 (hclose k i).1) hs
  have hP := small_action (A := (1-D) • B'.P - B.P) hgate
    (fun k i => gate_entry hd (hB k i).2.1 (hclose k i).2.1) ha
  have hQ := small_action (A := (1-D) • B'.Q - B.Q) hgate
    (fun k i => gate_entry hd (hB k i).2.2 (hclose k i).2.2) ht
  rw [error_split]
  convert small_add (small_add (small_diagonal hv hV herr) hE)
    (small_add (small_add hA hP) hQ) using 1
  ring
end
end Erdos366.Chain

