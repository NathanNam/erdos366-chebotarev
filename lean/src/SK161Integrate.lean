import SK161Pulse
import SK161Incidence
import SK161Density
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

omit [IsGalois ℚ E] in
/-- Integrate the singleton estimate over a nominal current interval.
The finite prime list can be arbitrary provided that it contains every
prime meeting the band pair. Only one label is selected at a time. -/
theorem old_interval (σ : Gal(E/ℚ)) (κ : ℝ) (hk : 0 < κ)
    (A : Finset Nat.Primes) (I J : Band) (hA : meets κ I J ⊆ A)
    (hbig : ∀ u ∈ Set.Icc (1/I.hi) (1/I.lo), Real.exp ((G:ℝ)/2) ≤ J.lo*u/κ)
    (hd : ∀ x y : ℝ, Real.exp ((G:ℝ)/2) ≤ x → x ≤ y →
      Real.log (y/x) / (Module.finrank ℚ E:ℝ) - tiny 4 G ≤
        Erdos366.Skeleton.Prime.intervalSum {σ} (Set.Icc x y)) :
    (1/I.lo - 1/I.hi) * (logSize J / (Module.finrank ℚ E:ℝ) - tiny 4 G) ≤
      ∑ p ∈ A, oldPair κ σ I J p := by
  let c := logSize J / (Module.finrank ℚ E:ℝ) - tiny 4 G
  let B := Set.Icc (1/I.hi) (1/I.lo)
  have hp (p : Nat.Primes) (_ : p ∈ A) : IntegrableOn (oldPulse κ σ J p) B :=
    pulse_int κ σ I J p
  have hc : (∫ _u in B, c) = (1/I.lo-1/I.hi)*c := by
    rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul,
      max_eq_left (sub_nonneg.mpr (one_div_le_one_div_of_le I.pos I.lt.le))]
  change (1/I.lo-1/I.hi)*c ≤ ∑ p ∈ A, ∫ u in B, oldPulse κ σ J p u
  rw [← hc,← integral_finsetSum A hp]
  refine setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    (integrable_finsetSum A hp) measurableSet_Icc ?_
  intro u hu
  have hu0 := (div_pos one_pos I.hi_pos).trans_le hu.1
  have hxy := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right J.lt.le hu0.le) hk.le
  rw [pulse_sum κ σ J A u hxy (fun p h => hA (old_contains_prime κ hk I J u hu p h))]
  have he := hd _ _ (hbig u hu) hxy
  rw [show J.hi*u/κ/(J.lo*u/κ) = J.hi/J.lo by have := J.pos; field_simp] at he
  exact he

/-- A single threshold works for all bands and all labels, although
the old bands and rational primes vary with the index. -/
theorem old_pairs (h : Erdos366.Skeleton.Prime.Spectral96) (hi : Imaginary E)
    (q : ∀ G : ℕ, Plan d G) (hg : geometry d q) :
    ∀ᶠ G : ℕ in atTop, ∀ i : ↥d.positiveMass, ∀ z ∈ (q G).current i,
      ∀ α, ∀ w ∈ (q G).old α, w.1 = z.1 →
      (1/z.2.2.lo - 1/z.2.2.hi) *
        (logSize w.2.2 / (Module.finrank ℚ E:ℝ) - tiny 4 G) ≤
      ∑ p ∈ large d (q G), oldPair (q G).κ₀ (w.2.1 * z.2.1⁻¹) z.2.2 w.2.2 p := by
  filter_upwards [old_clearance d q hg,old_density h hi] with G he hd
  intro i z hz α w hw hwz
  refine old_interval _ _ (q G).pos _ _ _ ?_ (he i z hz α w hw hwz) (hd _)
  intro p hp
  refine mem_biUnion.mpr ⟨α,mem_univ _,mem_biUnion.mpr ⟨w,hw,
    mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨z,hz,?_⟩⟩⟩⟩
  rwa [ite_eq_left hwz]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_interval
#print axioms Erdos366.Skeleton.Neutral.old_pairs
