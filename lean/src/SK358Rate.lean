import SK353End
import SK348End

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station Finset
set_option maxHeartbeats 2700000
variable {M k r j Z : ℕ} {I J : Type} {X u v : ℝ} (T : Slots E M) (g : Aut E)

variable (U : S → S → Prop) (w : S → S → ℕ) (τ : E →ₐ[ℚ] ℂ) {B : ℕ}

def size358 (E : Type) [Field E] [NumberField E] (M j k : ℕ) : ℝ :=
  1 + 120*(Module.finrank ℚ E:ℝ)*j*k*(rate353 E M:ℝ)

omit [IsGalois ℚ E] in
theorem one358 : 1 ≤ size358 E M j k := by
  unfold size358
  exact le_add_of_nonneg_right (by positivity)

theorem multiplier358 (hn : 0 < n) (hj : 1 ≤ j) (hk : 0 < k) :
    1 + (Fintype.card (Remaining (Supply T n j) (Move E n j) k):ℝ) * ((2 * rate353 E M * n : ℕ):ℝ) ≤
      size358 E M j k * (n:ℝ)^2 := by
  have hc := scalar_count hk (small T n hj)
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn' : (n:ℝ)+1 ≤ 2*n := by linarith
  refine (add_le_add (show (1:ℝ) ≤ (n:ℝ)^2 by nlinarith)
    (mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ ((2 * rate353 E M * n : ℕ):ℝ)))).trans ?_
  unfold size358
  push_cast
  calc
    _ ≤ (n:ℝ)^2 + (6*5) * (Module.finrank ℚ E:ℝ) * j * (2*(n:ℝ)) * k * (2*(rate353 E M:ℝ)*n) := by gcongr
    _ = _ := by ring


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.size358
#print axioms Erdos366.Skeleton.Neutral.one358
#print axioms Erdos366.Skeleton.Neutral.multiplier358
