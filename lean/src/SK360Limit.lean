import SK349End
import SK327Family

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open Interlace Station LiftChain
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000
variable {M j k b : ℕ}


omit [IsGalois ℚ E] in
theorem limit360 (D : Inputs x y P S L n) (F : ℕ → D.Plans)
    (R : (E →ₐ[ℚ] ℂ) → P → Coord n S → ℂ)
    (hn : 0 < n) (he : Even n) {H : ℝ}
    (hc : ∀ l, (F l).c = D.flag.c) (hd : ∀ l, (F l).d = D.flag.d)
    (hlim : ∀ (τ : E →ₐ[ℚ] ℂ) i a, Tendsto (fun l => τ ((F l).old i a)) atTop (𝓝 (R τ i a)))
    (hg : D.Ideal R) (hb : ∀ τ, Inputs.idealHS2 R τ < (H * (n:ℝ)^1)^2) :
    ∀ᶠ l in atTop, fit348 (D.replaceFlag (F l)) H 1 (1/2000) := by
  have hf := Inputs.factor_of_ideal (D:=D) (F:=F) (X:=R) hc hd hlim hg
  have hpos : 0 < cubic E n := by
    have hf' : 0 < Module.finrank ℚ E := Module.finrank_pos
    unfold cubic
    positivity
  have hε : 0 < (1/2000:ℝ)/4 * cubic E n := by positivity
  filter_upwards [Inputs.eventually_small he hf hε,
    Inputs.eventually_HS (D:=D) (F:=F) (X:=R) hlim hb] with l hs h₀
  exact ⟨(le_abs_self _).trans hs.le,h₀⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.limit360
