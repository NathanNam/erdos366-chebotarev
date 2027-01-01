import BandArchFinal
import BandLink
import BandConstantTerm
import BandConstantEnd

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

open Filter Global366.PulsePNT
open scoped Topology
theorem rest_converges (hm : 2 < M) (d : Pulse M) : BandRestConverges d := by
  obtain ⟨A,ha⟩ := tendsto_tableArch_unitBand hm d
  obtain ⟨B,hb⟩ := restCore_limit hm d
  refine ⟨A+B,?_⟩
  intro X D ht hl h0 h1 hd hw
  apply ((ha X D ht hl h0 h1 hd hw).add (hb.comp ht)).congr'
  filter_upwards with n
  simp only [Function.comp_apply]
  rw [← h1 n,bandRest_eq]

theorem pnt_of_single_band (hM : M.Prime) (hm : 2 < M) (d : Pulse M)
    {L : ℝ} (h : HasBandLimit d L) : PNT :=
  mean_implies_pnt ((band_convergence_iff hM hm d (rest_converges hm d)).mp ⟨L,h⟩)

theorem pnt_of_fixed_all (h : FixedTestLimits) : PNT := by
  apply pnt_of_fixed_limits h
  intro b
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max 3 b)
  have hm : 2 < p := by omega
  exact ⟨p, by omega, hprime, hm, rest_converges hm _⟩

theorem pnt_of_limits (h : PrimeLimits) : PNT :=
  pnt_of_fixed_all (prime_split.mp h).2

theorem scalar_iff_pnt : ScalarInput ↔ PNT :=
  ⟨scalar_implies_pnt, scalar_of_pnt⟩

theorem band_iff_pnt (hM : M.Prime) (hm : 2 < M) (d : Pulse M) :
    (∃ L : ℝ, HasBandLimit d L) ↔ PNT := by
  rw [band_convergence_iff hM hm d (rest_converges hm d)]
  exact ⟨mean_implies_pnt, fun hp => ⟨_,scalar_mean_iff.mp (scalar_of_pnt hp)⟩⟩

theorem fixed_implies_scalar (h : FixedTestLimits) : ScalarInput :=
  scalar_of_pnt (pnt_of_fixed_all h)

theorem prime_implies_scalar (h : PrimeLimits) : ScalarInput :=
  scalar_of_pnt (pnt_of_limits h)

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.rest_converges
#print axioms Reflection.pnt_of_single_band
#print axioms Reflection.pnt_of_fixed_all
#print axioms Reflection.pnt_of_limits
#print axioms Reflection.scalar_iff_pnt
#print axioms Reflection.band_iff_pnt
#print axioms Reflection.fixed_implies_scalar
#print axioms Reflection.prime_implies_scalar
