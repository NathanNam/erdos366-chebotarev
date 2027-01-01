import X68Source

namespace Erdos366.Scalar
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open NumberField
open Erdos366.Sep Erdos366.Tile Erdos366.Scale
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero

variable {E : Type} [Field E] [NumberField E] {q : Nat.Primes} (G : Fontaine.Branch q E)
local notation "A" => IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers E (Tile.place G)
local notation "F" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E (Tile.place G)

/-- The local step at the place of the branch has the logarithmic size used by 6.8(ii). -/
theorem log_step : Real.log (Tile.place G).step = digit G := by
  have h := radius_log G
  rw [radius,Real.log_inv,neg_div] at h
  exact neg_injective h

/-- Compatibility of the completion valuation with the chosen branch. -/
theorem localHeight_base (a : 𝓞 E) (ha : (a:E)≠0) :
    localHeight G (algebraMap (𝓞 E) A a) = -Real.log ‖G a‖ := by
  rw [localHeight,map_local_eq,valuedAdicCompletion_eq_valuation',← PPlace.abv_ofHom q]
  change -((WithZero.log ((Tile.place G).valuation E (a:E)) : ℤ) : ℝ)*digit G =
    -Real.log ((Tile.place G).abv (a:E))
  rw [FinPlace.abv_eq_step _ ha,Real.log_zpow,log_step,neg_mul]

theorem localHeight_nat {P : ℕ} (hP : 0<P) :
    localHeight G (P:A) = -Real.log ‖(P:ℂ_[q])‖ := by
  have ha : ((P:𝓞 E):E)≠0 := by
    rw [RingOfIntegers.coe_eq_algebraMap,map_natCast]
    exact Nat.cast_ne_zero.mpr hP.ne'
  have h := localHeight_base G (P:𝓞 E) ha
  rwa [map_natCast,RingOfIntegers.coe_eq_algebraMap,map_natCast,map_natCast] at h

/-- Every nonzero integral local element is a unit of height zero or costs at least one digit. -/
theorem local_cases (x : A) (hx : x≠0) :
    (localHeight G x=0 ∧ IsUnit x) ∨ digit G ≤ localHeight G x := by
  obtain ⟨l,hl⟩ := order_exists G x hx
  have hh : localHeight G x=l*digit G := by
    rw [localHeight,hl,WithZero.log_exp]
    simp
  rw [hh]
  by_cases h0 : l=0
  · subst l
    left
    refine ⟨by simp, isUnit_of_dvd_one ?_⟩
    rw [(adicCompletionIntegers.integers E (Tile.place G)).dvd_iff_le,hl]
    simp
  · right
    have hl1 : (1:ℝ)≤l := by exact_mod_cast (by omega : 1≤l)
    exact le_mul_of_one_le_left (digit_pos G).le hl1

theorem nat_cases {P : ℕ} (hP : 0<P) :
    (-Real.log ‖(P:ℂ_[q])‖=0 ∧ IsUnit (P:A)) ∨ digit G ≤ -Real.log ‖(P:ℂ_[q])‖ := by
  rw [← localHeight_nat G hP]
  apply local_cases G
  have hv : Valued.v (algebraMap A F (P:A)) ≠ 0 := by
    rw [← map_natCast (algebraMap (𝓞 E) A),map_local_eq,valuedAdicCompletion_eq_valuation',
      map_natCast]
    simpa using (Nat.cast_ne_zero.mpr hP.ne' : (P:E)≠0)
  intro h0
  rw [h0,map_zero,map_zero] at hv
  exact hv rfl

include G in
theorem nat_nonneg {P : ℕ} (hP : 0<P) : 0 ≤ -Real.log ‖(P:ℂ_[q])‖ := by
  rcases nat_cases G hP with h|h
  · exact le_of_eq h.1.symm
  · exact (digit_pos G).le.trans h

end
end Erdos366.Scalar
