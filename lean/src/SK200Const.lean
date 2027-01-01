import SK183ScalarRun
import SK183BandCells
import Degrees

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



open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Transcendence.Arith.Gauge

/-- Each cell has one nonnegative integer pole allowance shared by
every place above a resonant prime. Outside the bands it is zero. -/
def constQ200 (D : Mesh) (q : ℕ → ℕ) (s ρ : ℝ) (p : Nat.Primes) : ℕ :=
  if h : ∃ m, resonant D s ρ p m then q h.choose else 0

theorem constOn200 (D : Mesh) (q : ℕ → ℕ) {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ)
    {p : Nat.Primes} {m : ℕ} (hm : resonant D s ρ p m) :
    constQ200 D q s ρ p = q m := by
  have h : ∃ i, resonant D s ρ p i := ⟨m,hm⟩
  rw [constQ200, dite_eq_left h, resonantUnique183 D hs hρ h.choose_spec hm]

theorem constOff200 (D : Mesh) (q : ℕ → ℕ) {s ρ : ℝ} {p : Nat.Primes}
    (h : ¬∃ m, resonant D s ρ p m) : constQ200 D q s ρ p = 0 := by
  rw [constQ200,dite_eq_right h]

theorem constLight200 (E : Type) [Field E] [NumberField E]
    (D : Mesh) (q : ℕ → ℕ) (s ρ : ℝ) :
    Light (scalarCost183 (fun v : FinPlace E => constQ200 D q s ρ v.resPrime)) := by
  have hf : {v : FinPlace E | ∃ m, resonant D s ρ v.resPrime m}.Finite :=
    (finiteResonant183 D s ρ).preimage' (f := FinPlace.resPrime) fun p _ =>
      (FinPlace.finite_resPrime E p.val).subset fun _ h => congrArg Subtype.val h
  rw [light_iff_eventually, Place.eventually_iff_fin]
  filter_upwards [hf.eventually_cofinite_notMem] with v hv
  rw [scalarCost183, constOff200 D q hv, Nat.cast_zero, zero_mul]

/-- The degree factors disappear only after summing over all places
above each prime. The computation includes every ramified place. -/
theorem constMean200 (E : Type) [Field E] [NumberField E]
    (D : Mesh) (q : ℕ → ℕ) {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ) :
    HasMean (scalarCost183 (fun v : FinPlace E => constQ200 D q s ρ v.resPrime))
      (∑ m ∈ Finset.range D.N, (q m : ℝ) *
        ∑ p ∈ cellPrimes183 D s ρ m, Real.log p.val) := by
  have hl := constLight200 E D q s ρ
  refine ⟨hl,?_⟩
  have hf : Function.HasFiniteSupport (fun v => v.weight *
      scalarCost183 (fun w : FinPlace E => constQ200 D q s ρ w.resPrime) v) :=
    hl.hasFiniteSupport.mul_right _
  rw [mean_place, Place.finsum_split hf]
  simp only [scalarCost183, mul_zero, Finset.sum_const_zero, zero_add]
  rw [finsum_eq_sum_of_support_subset _ (s := fibres177 E (finiteResonant183 D s ρ).toFinset)]
  · rw [sumFibres177, resonantUnion183, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hm := constOn200 D q hs hρ ((memCell183 D s ρ m p).mp hp)
      calc
        _ = ∑ v : PPlace E p.val, v.place.weight *
            ((q m : ℝ) * Real.log p.val) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [show v.val.resPrime = p from Subtype.ext v.property, hm]
          rfl
        _ = _ := by rw [← Finset.sum_mul, Global366.sum_weights E p, one_mul]
    · intro m _ k _ hmk
      refine Finset.disjoint_left.mpr fun p hm hk => hmk ?_
      exact resonantUnique183 D hs hρ ((memCell183 D s ρ m p).mp hm)
        ((memCell183 D s ρ k p).mp hk)
  · intro v hv
    have h : ∃ m, resonant D s ρ v.resPrime m := by
      by_contra h
      exact hv (by simp only [constOff200 D q h, Nat.cast_zero, zero_mul, mul_zero])
    exact Finset.mem_biUnion.mpr ⟨v.resPrime, (Set.Finite.mem_toFinset _).mpr h,
      Finset.mem_image.mpr ⟨⟨v,rfl⟩, Finset.mem_univ _, rfl⟩⟩

/-- One scalar with all cell-wise pole bounds and the same archimedean
bound at every embedding, for any prescribed sequence of integer orders. -/
theorem constScalar200 (E : Type) [Field E] [NumberField E]
    (D : Mesh) (q : ℕ → ℕ) {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ)
    (H : ℝ) (hbig : |Real.log (discr E)| / Module.finrank ℚ E + 1 <
      H + ∑ m ∈ Finset.range D.N, (q m : ℝ) *
        ∑ p ∈ cellPrimes183 D s ρ m, Real.log p.val) :
    ∃ z : E, z ≠ 0 ∧ (∀ p : Nat.Primes, ∀ v : PPlace E p.val,
      ((¬∃ m, resonant D s ρ p m) → v.val.abv z ≤ 1) ∧
        ∀ m, resonant D s ρ p m → v.val.abv z ≤ (p.val:ℝ)^(q m)) ∧
      ∀ τ : E →ₐ[ℚ] ℂ, ‖τ z‖ ≤ Real.exp H := by
  obtain ⟨z,hz,hf,harch⟩ := scalarMean183 _ H (constMean200 E D q hs hρ) hbig
  refine ⟨z,hz,?_,harch⟩
  intro p v
  have hv := hf v.val
  rw [show v.val.resPrime = p from Subtype.ext v.property] at hv
  constructor
  · intro h
    rwa [constOff200 D q h, pow_zero] at hv
  · intro m hm
    rwa [constOn200 D q hs hρ hm] at hv

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.constQ200
#print axioms Erdos366.Skeleton.Neutral.constOn200
#print axioms Erdos366.Skeleton.Neutral.constOff200
#print axioms Erdos366.Skeleton.Neutral.constLight200
#print axioms Erdos366.Skeleton.Neutral.constMean200
#print axioms Erdos366.Skeleton.Neutral.constScalar200
