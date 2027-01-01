import B57Base
namespace Erdos366.Head
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Chain Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]


def price (m : ℕ) (H : ℝ) := H * (1 + m * (2*(H+1)) + m*(2+H)*H) + (2+H)

variable {v q s r' r : n → ℂ} {B' B : Matrix n n ℂ} {H δ : ℝ} {D : ℂ}

theorem split :
    valueY v B' q r' D - (diagonal v *ᵥ (s + B *ᵥ s) + r) =
      diagonal v *ᵥ ((q-s) + ((1-D) • B') *ᵥ (q-s) + ((1-D) • B' - B) *ᵥ s)
        + ((1-D) • r' - r) := by
  simp only [valueY, sub_mulVec, smul_mulVec, mulVec_sub, mulVec_add]
  abel

theorem valueY_error (hδ : 0 ≤ δ) (h1 : δ ≤ 1) (hd : ‖D‖ ≤ δ) (hh : 0 ≤ H)
    (hv : Small v H) (hb : ∀ i j, ‖B i j‖ ≤ H) (hs : Small s H) (hr : Small r H)
    (hB : ∀ i j, ‖B' i j - B i j‖ ≤ δ) (hq : Small (q-s) δ) (hR : Small (r'-r) δ) :
    Small (valueY v B' q r' D - (diagonal v *ᵥ (s + B *ᵥ s) + r))
      (price (Fintype.card n) H * δ) := by
  have hd1 := hd.trans h1
  have hp : 2 * δ + H * ‖D‖ ≤ (2+H) * δ := by nlinarith
  have hE := small_action (A := (1-D) • B') (by positivity : 0 ≤ 2*(H+1))
    (fun i j => gate_size hd1 (hb i j) h1 (hB i j)) hq
  have hA := small_action (A := (1-D) • B' - B) (by positivity : 0 ≤ (2+H)*δ)
    (fun i j => (gate_entry hd1 (hb i j) (hB i j)).trans hp) hs
  have hF : Small ((1-D) • r' - r) ((2+H)*δ) := fun i =>
    (gate_entry (x := r' i) hd1 (hr i) (hR i)).trans hp
  rw [split]
  convert small_add (small_diagonal hh hv (small_add (small_add hq hE) hA)) hF using 1
  unfold price
  ring

omit [Fintype n] [DecidableEq n] in
theorem valueZ_error (h1 : δ ≤ 1) (hd : ‖D‖ ≤ δ) (hh : 0 ≤ H)
    (hb : ∀ i j, ‖B i j‖ ≤ H) (hB : ∀ i j, ‖B' i j - B i j‖ ≤ δ) :
    ∀ i j, ‖valueZ B' D i j - B i j‖ ≤ (2+H)*δ := fun i j =>
  (gate_entry (hd.trans h1) (hb i j) (hB i j)).trans (by nlinarith)
end
end Erdos366.Head
