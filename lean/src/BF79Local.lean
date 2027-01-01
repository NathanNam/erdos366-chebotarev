import BF79Midpoint

namespace Erdos366.FreshGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor

/-- Child from either previous branch, in its own angular-bisector coordinates. -/
def radius (d : ℝ) : ℝ := Real.tan (half d (d^2/2))

theorem branch (d : ℝ) (b : Bool) :
    let c := if b then d else -d
    Real.tan ((Real.arctan (c+d^2/2)-Real.arctan (c-d^2/2))/2) = radius d := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte,radius,half,
      show -d+d^2/2 = -(d-d^2/2) by ring,show -d-d^2/2 = -(d+d^2/2) by ring,
      Real.arctan_neg,neg_sub_neg]
  · rfl

theorem local_cases {d : ℝ} (hp : 0 < d) (hd : d ≤ 1/100) (r : Bool) :
    let b := if r then d^2/2 else radius d
    ∃ (p : 0 < b) (g : Angle), Fits d (strip 0 b p) g := by
  cases r
  · obtain ⟨bp,bw,bm⟩ := bisect (d := d) (w := d^2/2) (by positivity) (by nlinarith)
    exact ⟨bp,layout hp hd (by positivity) rfl bp bw bm⟩
  · exact ⟨by simp; positivity,root hp hd⟩

end
end Erdos366.FreshGate
