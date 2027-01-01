import SK145Meet
import SK145Weight

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ)

variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G) (l k : ℕ)
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
variable (Z : ScaledModel v.val a.κ₀) (m : ℕ) [NeZero m]

variable (r : Parts d p v a Z m)

/-- The top reading together with the ordinary spare base supplies
the actual reserve test, which includes longer prefix taps. -/
def topRepresents : Prop :=
  fullReading d b p v a l k Z ≤ withBase d b p v a l Z m r.top

/-- The third meet term has to sit below the selected extension.
Only the two directions of length control used at the consumer appear. -/
def lengths : Prop :=
  ∀ j : Places d a,
    r.pre j ⊔ r.extra j ≤ r.top j ∧
    (r.top j).len - (r.pre j).len ≤
      Asymptotic.const Z.U (a.out.mass * topUnit d b a l k j.1) ∧
    Asymptotic.const Z.U (a.out.mass * overlap d b t p v) ≤
      (sharedProbe d p v a Z m r j).len - (r.pre j).len

theorem tupleUpgrade (h : lengths d b t p v a l k Z m r) (j : Places d a) :
    (zRead d p v a Z m j (r.top j)).UB
      (zRead d p v a Z m j (sharedProbe d p v a Z m r j))
      (Asymptotic.const Z.U (tupleFee d b t p v a l k j)) := by
  obtain ⟨h₁,h₂,h₃⟩ := h j
  have hc : sharedProbe d p v a Z m r j ≤ r.top j := inf_le_right.trans h₁
  apply (Probe.read_ub (.of_forall fun _ => zTyped d a m j) _ _).weaken
  rw [Probe.defect_of_ge hc, tupleFee, mul_sub, map_sub]
  have hd := sub_le_sub h₂ h₃
  rwa [sub_sub_sub_cancel_right] at hd

/-- Each coordinate tuple keeps its own argument. Only the total
length budget is added, with no independence of these arguments. -/
theorem completion (hr : topRepresents d b p v a l k Z m r)
    (h : lengths d b t p v a l k Z m r) :
    (fullReading d b p v a l k Z).cost ≤
      (withBase d b p v a l Z m (sharedProbe d p v a Z m r)).cost +
      Asymptotic.const Z.U (normalizer (first d a) *
        (extensionLength d b a l k - overlap d b t p v)) := by
  have hu : (batchRead d p v a Z m r.top).UB
      (batchRead d p v a Z m (sharedProbe d p v a Z m r))
      (∑ j : Places d a, Asymptotic.const Z.U (tupleFee d b t p v a l k j)) :=
    Read.ub_finset_sup fun j _ => tupleUpgrade d b t p v a l k Z m r h j
  rw [← map_sum,tupleTotal] at hu
  exact (Read.cost_mono hr).trans (hu.sup_left (baseReading d b p v a l Z)).cost

end
end Erdos366.Skeleton.Neutral
