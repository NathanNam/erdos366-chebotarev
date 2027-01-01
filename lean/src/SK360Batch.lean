import SK360Limit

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
set_option maxHeartbeats 1700000
set_option maxRecDepth 9000
variable {M j k b : ℕ}

variable {X : ℝ} (T : Slots E M)

omit [IsGalois ℚ E] in
theorem batch360 {I J : Type} [Fintype I] [Fintype J] {r : ℕ} {H : ℝ}
    (W : Batch T I J (copies r)) (hk : 0 < k) (hr : 0 < r)
    (hc : 1 ≤ Fintype.card (Incoming I J k)) (hX : 192 ≤ X)
    (G : ℕ → W.Layout hk X x y n)
    (R : (E →ₐ[ℚ] ℂ) → Incoming I J k → Coord n (Remaining I J k) → ℂ)
    (hn : 0 < n) (he : Even n)
    (ha : ∀ l, (G l).c = (G 0).c) (hd : ∀ l, (G l).d = (G 0).d)
    (hlim : ∀ (τ : E →ₐ[ℚ] ℂ) i a, Tendsto (fun l => τ ((G l).old i a)) atTop (𝓝 (R τ i a)))
    (hg : (W.made hk hr hc hX (G 0)).Ideal R)
    (hb : ∀ τ, Inputs.idealHS2 R τ < (H * (n:ℝ)^1)^2) :
    ∀ᶠ l in atTop, fit348 (W.made hk hr hc hX (G l)) H 1 (1/2000) := by
  let D := W.made hk hr hc hX (G 0)
  have eq : counts D.marked = (W.sheet hk).sourceOrders X := (W.sheet hk).count X
  let A (l : ℕ) : Plan x y n (counts D.marked) (W.scalar k X) := by rw [eq]; exact G l
  have hp (l : ℕ) : (A l).c = (G l).c ∧ (A l).d = (G l).d ∧ (A l).old = (G l).old :=
    cast_plan n eq (G l)
  have hf : D.flag.c = (G 0).c ∧ D.flag.d = (G 0).d ∧ D.flag.old = (G 0).old :=
    cast_plan n ((W.sheet hk).count X) (G 0)
  have hl : ∀ (τ : E →ₐ[ℚ] ℂ) i a, Tendsto (fun l => τ ((A l).old i a)) atTop (𝓝 (R τ i a)) := by
    intro τ i a
    exact (hlim τ i a).congr (fun l => congrArg τ (congrFun (congrFun (hp l).2.2.symm i) a))
  have hv := limit360 D A R hn he (fun l => (hp l).1.trans ((ha l).trans hf.1.symm))
    (fun l => (hp l).2.1.trans ((hd l).trans hf.2.1.symm)) hl hg hb
  filter_upwards [hv] with l h
  have hu : D.replaceFlag (A l) = W.made hk hr hc hX (G l) := rfl
  rw [hu] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.batch360
