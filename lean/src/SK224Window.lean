import SK183BandCells
import OAI.NumberTheory.Beal.PrimeEstimate.Main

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


open Real Erdos366.Skeleton.ShortRows

/-- All mesh cells fit between the two extreme bands. The half-open
prime interval avoids the initial band, and its Mertens error costs at
most one independently of the length of the run. -/
theorem window224 (D : Mesh) {ρ : ℝ} (hr : 1 < ρ) :
    ∀ᶠ L : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∃ Q : Finset Nat.Primes,
      (∀ p ∈ Q, ρ^j / D.z 0 < (p.val:ℝ) ∧ (p.val:ℝ) ≤ ρ^(j+L)/D.z D.N) ∧
      (L:ℝ)*Real.log ρ - (Real.log (D.z D.N)-Real.log (D.z 0)+1) ≤
        ∑ p ∈ Q, Real.log (p.val:ℝ)/p.val := by
  obtain ⟨c,hc,h⟩ := PrimeEstimate.result.mertens
  obtain ⟨a,ha⟩ := eventually_atTop.1 h
  have hp := zero_lt_one.trans hr
  have hl := log_pos hr
  have h0 := D.positive
  have hN := bandPos183 D (m := D.N) le_rfl
  have ht : Tendsto (fun i : ℕ => (i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop
    ((log (D.z D.N) - log (D.z 0))/log ρ))] with L hL
  filter_upwards [ht.eventually (eventually_ge_atTop ((a+log (D.z 0))/log ρ))] with j hj
  let X := log (ρ^j / D.z 0)
  let Y := log (ρ^(j+L) / D.z D.N)
  have hx : X = (j:ℝ)*log ρ - log (D.z 0) := by
    rw [show X = log (ρ^j / D.z 0) from rfl,log_div (pow_ne_zero _ hp.ne') h0.ne',log_pow]
  have hy : Y = ((j:ℝ)+L)*log ρ - log (D.z D.N) := by
    rw [show Y = log (ρ^(j+L) / D.z D.N) from rfl,log_div (pow_ne_zero _ hp.ne') hN.ne',
      log_pow,Nat.cast_add]
  have hax : a ≤ X := by
    rw [hx,le_sub_iff_add_le]
    exact (div_le_iff₀ hl).mp hj
  have hxy : X ≤ Y := by
    rw [hx,hy]
    linarith only [(div_le_iff₀ hl).mp hL]
  let Q := PrimeEstimate.primes Y \ PrimeEstimate.primes X
  have mem (p : Nat.Primes) : p ∈ Q ↔ X < log p.val ∧ log p.val ≤ Y := by
    rw [show Q = PrimeEstimate.primes Y \ PrimeEstimate.primes X from rfl,
      Finset.mem_sdiff,PrimeEstimate.mem_primes,PrimeEstimate.mem_primes,not_le,and_comm]
  refine ⟨Q,?_,?_⟩
  · intro p hq
    have hp' : 0 < (p.val:ℝ) := Nat.cast_pos.mpr p.property.pos
    exact ⟨(log_lt_log_iff (div_pos (pow_pos hp _) h0) hp').mp ((mem p).mp hq).1,
      (log_le_log_iff hp' (div_pos (pow_pos hp _) hN)).mp ((mem p).mp hq).2⟩
  have hw := (abs_le.mp (ha X hax Y hxy Q
    (fun p h1 h2 => (mem p).mpr ⟨h1,h2.le⟩)
    (fun p hq => ⟨((mem p).mp hq).1.le,((mem p).mp hq).2⟩))).1
  have he : exp (-c * √X) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sqrt_nonneg _))
  linarith only [hx,hy,hw,he]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.window224
