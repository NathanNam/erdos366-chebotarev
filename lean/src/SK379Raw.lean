import SK375Layout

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


open Global366.SlotEnergy.Component
open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

open Global366.SlotEnergy.Component.Splice Global366.SlotEnergy.Component.Splice.Cross
open Census Masked LiftChain NumberField Finset Interlace
variable {K : Type} [Field K] [NumberField K] {M j : ℕ}
open Net
set_option maxHeartbeats 5800000
variable (T : Slots K M)

theorem listing379 :
    ∃ d : Listing (Aut K), ∀ t b, (d.seq t b).Pairwise (fun i l => T.label i ≤ T.label l) := by
  let _ : LinearOrder (Aut K) := Guide.rankOrder T.label
  let U := (univ : Finset (Aut K))
  refine ⟨⟨fun _ _ => U.sort (· ≤ ·),fun _ _ => U.sort_nodup (· ≤ ·),
    fun _ _ i => (U.mem_sort (· ≤ ·)).mpr (mem_univ i)⟩,?_⟩
  intro t b
  exact (U.pairwise_sort (· ≤ ·)).imp (fun h => Guide.code_le (p:=T.label) h)

def raw379 (e : Event (Aut K)) := e.l*M + T.label e.who

def mid379 (M n : ℕ) := (n+1)*M

def level379 (n : ℕ) (e : Event (Aut K)) :=
  if e.up then raw379 T e else 2*mid379 M n - raw379 T e

def tag379 (n : ℕ) (e : Event (Aut K)) := 2 * level379 T n e + 1

theorem below379 {e f : Event (Aut K)} (h : e.l < f.l) : raw379 T e < raw379 T f := by
  have h₀ := Nat.mul_le_mul_right M (show e.l + 1 ≤ f.l from h)
  rw [Nat.add_mul,one_mul] at h₀
  have h₁ := T.lt e.who
  unfold raw379
  omega

theorem bound379 {e : Event (Aut K)} (h : e.l ≤ n) : raw379 T e < mid379 M n := by
  have h₀ := Nat.mul_le_mul_right M h
  have h₁ := T.lt e.who
  unfold raw379 mid379
  rw [Nat.add_mul,one_mul]
  omega

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.listing379
#print axioms Erdos366.Skeleton.Neutral.raw379
#print axioms Erdos366.Skeleton.Neutral.mid379
#print axioms Erdos366.Skeleton.Neutral.level379
#print axioms Erdos366.Skeleton.Neutral.tag379
#print axioms Erdos366.Skeleton.Neutral.below379
#print axioms Erdos366.Skeleton.Neutral.bound379
