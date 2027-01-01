import SK250Markers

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


open PowerPrice

/-- Transfer the actual real sensor scale to any positive integral
Hermite scale. Both sides include the multiplier of the penalty. -/
theorem scale250 {r m : ℝ} {B : ℕ} (hr : 0 < r) (_hm : 0 < m) (hB : 0 < B) (k : ℕ) :
    -r * pen m r k = -(B:ℝ) * pen (r*m/B) B k := by
  have h : 0 < (B:ℝ) := by exact_mod_cast hB
  rw [pen,pen,mul_div_cancel₀ _ h.ne']
  field_simp

theorem attenuation250 {S X : Type} {ι : S → Type} [Fintype S]
    (z : Var X ι → ℂ) (m : S → ℝ) (r : ℝ) (B : ℕ) (hr : 0 < r) (hB : 0 < B)
    (hm : ∀ s, 0 < m s)
    (hz : ∀ (s : S) (k : Fin (Nat.card X)),
      ‖z (.inr (s,k))‖ = Real.exp (-r * pen (m s) r k.val))
    (k : S → Fin (Nat.card X)) :
    ‖∏ s, PowerPrice.mark z s (k s)‖ = Real.exp (-(B:ℝ) * ∑ s,
      Erdos366.Hermite.penalty (-(Real.log (r*m s/B))/2) ((k s).val / (B:ℝ))) := by
  apply markers250 z (fun s => r*m s/B) B hB
    (fun s => div_pos (mul_pos hr (hm s)) (Nat.cast_pos.mpr hB)) _ k
  intro s j
  rw [hz,scale250 hr (hm s) hB]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scale250
#print axioms Erdos366.Skeleton.Neutral.attenuation250
