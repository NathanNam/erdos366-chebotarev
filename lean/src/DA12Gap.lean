import DA12Shift
import DA12Sites

namespace Erdos366.Phases
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Real

open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.RegisterGate Erdos366.SplitDigits Erdos366.BatchGate
open Erdos366.UniformStep Erdos366.RunFactors
variable {β E : Type} [Field E] [NumberField E] {H G : ℕ}

/-- A centered band has both endpoints in the slot used for injection
on the auxiliary circle. -/
def Local (G : ℕ) (r : Entry β E) :=
  -((G:ℝ)/2) ≤ log r.lo ∧ log r.hi ≤ (G:ℝ)/2

theorem gap_install {K : Type} {t : Fin H → ℝ} {c : β → ℝ}
    {B : List (Raw H β E)} {A : K → List (Raw H β E)}
    (pos : ∀ l, 0 < c l) (small : ∀ l, |log (c l)| ≤ (G:ℝ)/2)
    (gap : ∀ i j, i < j → t i + 4*G < t j)
    (old : ∀ a, ∀ r ∈ A a, Local G r.2) (step : ∀ r ∈ B, Local G r.2)
    (order : ∀ a, ∀ r ∈ A a, ∀ b ∈ B, b.1 < r.1) :
    Separate G c (fun a => (A a).map (shift t)) (B.map (shift t)) := by
  intro a r hr b hb
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
  have h := output_gap gap (order a u hu v hv) (step v hv).2 (old a u hu).1
  rw [log_mul (pos _).ne' ((shift t v).pos.trans_le (shift t v).order).ne',
      log_mul (pos _).ne' (shift t u).pos.ne',shift_lo,shift_hi]
  linarith only [h,(abs_le.mp (small (shift t v).leaf)).2,
    (abs_le.mp (small (shift t u).leaf)).1]

/-- Every translated nominal point has an offset in the same box,
even when a pattern has several entries at the same index. -/
theorem in_slot {t : Fin H → ℝ} {r : Raw H β E} {x : ℝ} (locality : Local G r.2)
    (lo : log (shift t r).lo ≤ x) (hi : x ≤ log (shift t r).hi) :
    |x-t r.1| ≤ (G:ℝ)/2 := by
  rw [shift_lo] at lo
  rw [shift_hi] at hi
  exact abs_le.mpr ⟨by linarith only [lo,locality.1],by linarith only [hi,locality.2]⟩

theorem bands_inject {t : Fin H → ℝ} {R : ℝ} {a b : Raw H β E} {x y : ℝ} {z : ℤ}
    (inj : Injects G R t) (ha : Local G a.2) (hb : Local G b.2)
    (xa : log (shift t a).lo ≤ x) (ax : x ≤ log (shift t a).hi)
    (yb : log (shift t b).lo ≤ y) (by' : y ≤ log (shift t b).hi)
    (eq : x = y+z*R) : a.1=b.1 ∧ x=y ∧ z=0 := by
  obtain ⟨jl,_,hz⟩ := inj a.1 b.1 (x-t a.1) (y-t b.1) z
    (in_slot ha xa ax) (in_slot hb yb by') (by linarith only [eq])
  exact ⟨jl,by simpa [hz] using eq,hz⟩

end
end Erdos366.Phases
