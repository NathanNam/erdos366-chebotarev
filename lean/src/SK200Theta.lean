import PntWeak
import SK183BandCells
import SK183ScalarRun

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


open Asymptotics
open Erdos366.Skeleton.ShortRows
open Chebyshev

/-- The local PNT backport gives ψ. The prime-power discrepancy is
O(√x), so it disappears at the scale used for the bands. -/
theorem thetaPnt200 :
    Tendsto (fun x : ℝ => θ x / x) atTop (𝓝 1) := by
  have hs : Real.sqrt =o[atTop] (id : ℝ → ℝ) := by
    apply (isLittleO_iff_tendsto (by intro x hx; rw [show x = 0 from hx, Real.sqrt_zero])).mpr
    simp only [id_eq, Real.sqrt_div_self]
    exact Real.tendsto_sqrt_atTop.inv_tendsto_atTop
  have h := (isBigO_psi_sub_theta_sqrt.trans_isLittleO hs).tendsto_div_nhds_zero
  simpa only [Pi.sub_apply, id_eq, sub_div, sub_sub_cancel, sub_zero] using
    tendsto_psi_div_atTop.sub h

theorem thetaScale200 {ρ c : ℝ} (hρ : 1 < ρ) (hc : 0 < c) :
    Tendsto (fun j : ℕ => θ (c * ρ^j) / ρ^j) atTop (𝓝 c) := by
  have h := (thetaPnt200.comp
    ((tendsto_pow_atTop_atTop_of_one_lt hρ).const_mul_atTop hc)).mul_const c
  rw [one_mul] at h
  refine h.congr fun j => ?_
  change θ (c * ρ^j) / (c * ρ^j) * c = θ (c * ρ^j) / ρ^j
  rw [mul_comm c (ρ^j), ← div_div, div_mul_cancel₀ _ hc.ne']

/-- A lower bound keeps the closed endpoints of the local condition.
If the endpoints are reversed, the same argument still applies. -/
theorem thetaLower200 (T : Finset Nat.Primes) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hT : ∀ p : Nat.Primes, (p.val : ℝ) ∈ Set.Icc a b → p ∈ T) :
    θ b - θ a ≤ ∑ p ∈ T, Real.log p.val := by
  let B := (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime
  have h₁ : (∑ p ∈ B with ((p : ℕ) : ℝ) ≤ a, Real.log p) ≤ θ a := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨h,hp⟩ := Finset.mem_filter.mp hp
      obtain ⟨h,hp'⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp'.pos,(Nat.le_floor_iff ha).mpr hp⟩,hp'⟩
    · intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
  have h₂ : (∑ p ∈ B with ¬((p : ℕ) : ℝ) ≤ a, Real.log p) ≤ ∑ p ∈ T, Real.log p.val := by
    let toNat : Nat.Primes → ℕ := fun p => p.val
    have he : (∑ p ∈ T, Real.log p.val) =
        ∑ p ∈ T.image toNat, Real.log ((p : ℕ) : ℝ) := by
      rw [Finset.sum_image (show Set.InjOn toNat T from fun _ _ _ _ h => Subtype.ext h)]
    rw [he]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨h,hp⟩ := Finset.mem_filter.mp hp
      obtain ⟨h,hp'⟩ := Finset.mem_filter.mp h
      exact Finset.mem_image.mpr ⟨⟨p,hp'⟩,hT _ ⟨(lt_of_not_ge hp).le,
        (Nat.le_floor_iff hb).mp (Finset.mem_Ioc.mp h).2⟩,rfl⟩
    · intro p hp _
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
      exact Real.log_nonneg (by exact_mod_cast q.prop.one_le)
  have hh := add_le_add h₁ h₂
  rw [Finset.sum_filter_add_sum_filter_not] at hh
  exact sub_le_iff_le_add'.mpr hh

/-- The one-sided prime mass estimate on any fixed band. No order
assumption on the endpoints and no uniformity in ρ are needed. -/
theorem thetaCell200 (D : Mesh) {ρ : ℝ} (hρ : 1 < ρ) {m : ℕ} (hm : m < D.N)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, 1/D.z m - ρ/D.z (m+1) - ε ≤
      (∑ p ∈ cellPrimes183 D (ρ^j) ρ m, Real.log p.val) / ρ^j := by
  have hρ₀ := zero_lt_one.trans hρ
  have ha := div_pos hρ₀ (bandPos183 D hm)
  have hb := div_pos one_pos (bandPos183 D hm.le)
  have h := (thetaScale200 hρ hb).sub (thetaScale200 hρ ha)
  filter_upwards [h.eventually (lt_mem_nhds (sub_lt_self _ hε))] with j hj
  refine le_trans (le_of_lt hj) ?_
  have hs := pow_pos hρ₀ j
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hs.le
  refine thetaLower200 _ _ _ (mul_pos ha hs).le (mul_pos hb hs).le ?_
  intro p hp
  rw [cellIcc183 D _ _ hm p]
  simpa only [div_mul_eq_mul_div, one_mul] using hp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.thetaPnt200
#print axioms Erdos366.Skeleton.Neutral.thetaScale200
#print axioms Erdos366.Skeleton.Neutral.thetaLower200
#print axioms Erdos366.Skeleton.Neutral.thetaCell200
