import SK1169Tilt

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset WindowPrice Profile
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxRecDepth 60000
set_option maxHeartbeats 8000000
variable {v : FinPlace E} {κ : ℝ} (M : ScaledModel v κ) {X : Type} {A : Env X}

variable [Finite X] [Nonempty X] [M.WindowLaws]
/- The product denominator gives an equality of reads, before any
asymptotic operation, with the same signed shift on both sides. -/
omit [IsGalois ℚ E] in
theorem reclear1169 (w u : Win E A) (hc : u.cut = w.cut)
    (hx : ∀ z, (u.x z:E) / (u.d:E) = (w.x z:E) / (w.d:E)) (B : Band) (h δ : ℝ) :
    u.read M B h (u.slope v κ + δ) = w.read M B h (w.slope v κ + δ) := by
  let p : Win E A := { w with
    x := fun z => u.d * w.x z
    typed := w.typed.post (fun z => u.d * z) }
  have hw : (w.d:E) ≠ 0 := by exact_mod_cast w.ne
  have hu : (u.d:E) ≠ 0 := by exact_mod_cast u.ne
  have he (z) : p.x z = w.d * u.x z := by
    change u.d * w.x z = w.d * u.x z
    apply Subtype.ext
    change (u.d:E) * (w.x z:E) = (w.d:E) * (u.x z:E)
    rw [mul_comm (u.d:E),mul_comm (w.d:E)]
    exact ((div_eq_div_iff hu hw).mp (hx z)).symm
  have h₁ := multiply1169 M u p w.d w.ne hc.symm he B h (u.slope v κ + δ)
  have h₂ := multiply1169 M w p u.d u.ne rfl (fun _ => rfl) B h (w.slope v κ + δ)
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  unfold Win.slope
  congr 1
  ring


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reclear1169
