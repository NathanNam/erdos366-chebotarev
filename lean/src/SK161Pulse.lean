import SK139Prime
import SK160End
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
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

open Erdos366.Skeleton.Prime (coefficient intervalSum)

/-- u is the reciprocal of the nominal current coordinate. The common
leaf share cancels from the incidence test. We integrate in u, hence du
has no further density. Endpoints in this integral have measure zero. -/
def oldPulse (κ : ℝ) (σ : Gal(E/ℚ)) (J : Band) (p : Nat.Primes) : ℝ → ℝ :=
  {u : ℝ | (p.val:ℝ) ∈ Set.Icc (J.lo*u/κ) (J.hi*u/κ)}.indicator
    (fun _ => coefficient {σ} p.val * (Real.log p.val / p.val))

def oldPair (κ : ℝ) (σ : Gal(E/ℚ)) (I J : Band) (p : Nat.Primes) : ℝ :=
  ∫ u in Set.Icc (1/I.hi) (1/I.lo), oldPulse κ σ J p u

omit [IsGalois ℚ E] in
theorem pulse_int (κ : ℝ) (σ : Gal(E/ℚ)) (I J : Band) (p : Nat.Primes) :
    IntegrableOn (oldPulse κ σ J p) (Set.Icc (1/I.hi) (1/I.lo)) := by
  refine (integrableOn_const (s := Set.Icc (1/I.hi) (1/I.lo)) (isCompact_Icc.measure_lt_top.ne)).indicator ?_
  change MeasurableSet ({u : ℝ | J.lo*u/κ ≤ (p.val:ℝ)} ∩ {u : ℝ | (p.val:ℝ) ≤ J.hi*u/κ})
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le measurable_const (by fun_prop))

omit [IsGalois ℚ E] in
attribute [-instance] Set.decidableMemIcc in
theorem pulse_sum (κ : ℝ) (σ : Gal(E/ℚ)) (J : Band) (A : Finset Nat.Primes)
    (u : ℝ) (hxy : J.lo*u/κ ≤ J.hi*u/κ)
    (hA : ∀ p : Nat.Primes, (p.val:ℝ) ∈ Set.Icc (J.lo*u/κ) (J.hi*u/κ) → p ∈ A) :
    (∑ p ∈ A, oldPulse κ σ J p u) =
      intervalSum {σ} (Set.Icc (J.lo*u/κ) (J.hi*u/κ)) := by
  simp only [oldPulse,Set.indicator_apply,Set.mem_ofPred_eq]
  rw [← sum_filter,intervalSum,csSup_Icc hxy]
  refine sum_bij (fun p _ => p.val) ?_ ?_ ?_ (by intros; rfl)
  · intro p hp
    have hV := (mem_filter.mp hp).2
    rw [mem_filter]
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hV.2)),p.property,hV⟩
  · intro p _ q _ he
    exact Subtype.ext he
  · intro m hm
    rw [mem_filter] at hm
    obtain ⟨_,hp,hV⟩ := hm
    exact ⟨⟨m,hp⟩,mem_filter.mpr ⟨hA ⟨m,hp⟩ hV,hV⟩,rfl⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldPulse
#print axioms Erdos366.Skeleton.Neutral.oldPair
#print axioms Erdos366.Skeleton.Neutral.pulse_int
#print axioms Erdos366.Skeleton.Neutral.pulse_sum
