import SK156End
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
set_option maxHeartbeats 6500000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {G : ℕ} {C I : Type}

/-- A single integral linear combination using only rows at the requested depth. -/
def atDepth (M : Matrix I C (𝓞 E)) (h : I → ℝ) (r : C → 𝓞 E) (t : ℝ) : Prop :=
  ∃ (n : ℕ) (idx : Fin n → I) (a : Fin n → 𝓞 E),
    (∀ j, h (idx j) = t) ∧ ∀ c, r c = ∑ j, a j * M (idx j) c

omit [NumberField E] in
theorem atDepth_single (M : Matrix I C (𝓞 E)) (h : I → ℝ) (r : C → 𝓞 E) (t : ℝ)
    (i : I) (hi : h i = t) (hr : ∀ c, r c = M i c) : atDepth M h r t := by
  refine ⟨1,fun _ => i,fun _ => 1,fun _ => hi,fun c => ?_⟩
  simp [hr c]

variable [Fintype C] (R : Readings E C G)

/-- Priming and mixing are common to all rows and preserve integral combinations. -/
theorem signal_combination (u : Fin R.A) (z : Fin (batch G)) (M : Matrix I C (𝓞 E))
    {n : ℕ} (idx : Fin n → I) (a : Fin n → 𝓞 E)
    (r : C → 𝓞 E) (hr : ∀ c, r c = ∑ j, a j * M (idx j) c) (x : R.Ω) :
    signal R u z r x = ∑ j, a j * signal R u z (M (idx j)) x := by
  unfold signal
  simp only [hr, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.atDepth
#print axioms Erdos366.Skeleton.Neutral.atDepth_single
#print axioms Erdos366.Skeleton.Neutral.signal_combination
