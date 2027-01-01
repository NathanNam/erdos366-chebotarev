import SK359End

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
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000
variable {M k j : ℕ} {X : ℝ} (T : Slots E M)
local notation "W[" n "," j "]" => fixedBatch T n j
local notation "L[" n "," j "]" => Lowering (Supply T n j) (Move E n j)
local notation "U[" n "," j "," k "]" => Remaining (Supply T n j) (Move E n j) k

def orbitSet367 (a : L[n,j]) : Set L[n,j] :=
  {d | ∃ e : Equiv.Perm (Aut E), (∀ g, T.label (e g) = T.label g) ∧ lower343 T e n j a = d}

omit [IsGalois ℚ E] in
theorem mem367 (a : L[n,j]) : a ∈ orbitSet367 T a := by
  refine ⟨Equiv.refl _,fun _ => rfl,?_⟩
  rcases a with (⟨(s|v),b⟩|v) <;> rfl

omit [IsGalois ℚ E] in
theorem closed367 (a : L[n,j]) (p : Aut E) :
    orbitSet367 T a = orbitSet367 T (lower343 T (Equiv.swap (anchor343 T p) p) n j a) := by
  let σ := Equiv.swap (anchor343 T p) p
  have hc (b : L[n,j]) (e : Equiv.Perm (Aut E)) :
      lower343 T (σ.trans e) n j b = lower343 T e n j (lower343 T σ n j b) := by
    rcases b with (⟨(s|v),c⟩|v) <;> rfl
  have hi : lower343 T σ n j (lower343 T σ n j a) = a := by
    have hj (p' : Aut E) : σ (σ p') = p' := Equiv.swap_apply_self _ _ _
    rcases a with (⟨(s|⟨v,t⟩),c⟩|⟨v,t⟩)
    · rfl
    · exact congrArg (fun z => (Sum.inl (Sum.inr (z,t),c) : L[n,j])) (hj v)
    · exact congrArg (fun z => (Sum.inr (z,t) : L[n,j])) (hj v)
  ext d
  constructor
  · rintro ⟨e,h,rfl⟩
    refine ⟨σ.trans e,fun g => (h (σ g)).trans (swap344 T p g),?_⟩
    exact (hc _ e).trans (congrArg (lower343 T e n j) hi)
  · rintro ⟨e,h,rfl⟩
    exact ⟨σ.trans e,fun g => (h (σ g)).trans (swap344 T p g),hc a e⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.orbitSet367
#print axioms Erdos366.Skeleton.Neutral.mem367
#print axioms Erdos366.Skeleton.Neutral.closed367
