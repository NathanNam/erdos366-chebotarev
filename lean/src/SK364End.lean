import SK364Order
import SK363End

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
open Global366.SlotEnergy.Component
open Finset
set_option maxHeartbeats 1400000
variable (U : S → S → Prop) (w : S → S → ℕ)
  {q : P → Profile (Aut E)} {f : S → Profile (Aut E)} (F : Global366.SlotEnergy.Component.Plan x y n q f)
  (g : Aut E) (u : ℝ) (hu : 0 < u) (b : ℕ) (hb : 0 < b)


open Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station
variable {M k j : ℕ} {X : ℝ} (T : Slots E M)
local notation "U[" n "," j "," k "]" => Remaining (Supply T n j) (Move E n j) k
local notation "W[" n "," j "]" => fixedBatch T n j
local notation "V[" n "," j "," k "]" => U[n,j,k] → U[n,j,k] → ℕ

omit [IsGalois ℚ E] in
theorem ranked364 {hk : 0 < k} (A : Batch.Layout W[n,j] hk X x y n) (v : V[n,j,k])
    (hv : protects359 T A v)
    (C : Option U[n,j,k] → ℕ) (z : U[n,j,k] → ℕ)
    (hs : ∀ a, C none ≠ C (some a))
    (hc : ∀ a d, allowed357 T a d → C (some a) = C (some d))
    (hco : ∀ a d, C a < C d → A.r a < A.r d)
    (ht : ∀ i l, C (some i) = C (some l) → z i ≤ z l →
      ∀ p s, 0 < s → sorted343 T W[n,j] i X p s ≤ sorted343 T W[n,j] l X p s) :
    ordered359 T A v := by
  let f' := fun l : U[n,j,k] => sorted343 T W[n,j] l X
  obtain ⟨r,hr,h₀,h₁⟩ := order364 (n:=n) C z
    (fun i l => ∀ p s, 0 < s → f' i p s ≤ f' l p s) hs ht
  refine ⟨r,hr,?_⟩
  intro p s h
  refine adapt363 (allowed357 T) v A p s h f' (flip357 T n j k p)
    (fun _ => ⟨p,rfl⟩) (fun i => permute357 T p i X s) r C hr hc hco h₀ ?_
    (fun τ => hv.2 p τ s h)
  intro i a ha
  rcases h₁ i a ha with hh|⟨l,hl,hh⟩
  · exact Or.inl hh
  · exact Or.inr ⟨l,hl,hh p s h⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ranked364
