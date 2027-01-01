import BO78Family
import OAI.NumberTheory.Transcendence.Arith.Local.Basic

namespace Erdos366.RingGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
open NumberField OAI.NumberTheory.Transcendence.Arith
open IsLocalRing
variable {K : Type} [Field K] [NumberField K]

abbrev IntegersAt (v : FinPlace K) := Local.integers v.place.Completion

def embed (v : FinPlace K) : 𝓞 K →+* IntegersAt v :=
  ((algebraMap K v.place.Completion).comp (algebraMap (𝓞 K) K)).codRestrict
    (IntegersAt v) fun x => by
      change ‖algebraMap K v.place.Completion (x : K)‖ ≤ 1
      rw [Place.norm_algebraMap]
      exact v.abv_le_one x

def OneStep (v : FinPlace K) (δ : 𝓞 K) :=
  ‖algebraMap K v.place.Completion (δ : K)‖ = v.step ^ (-1 : ℤ)

/-- A single global integer has order one at every specified place. -/
theorem common_step (s : Finset (FinPlace K)) :
    ∃ δ : 𝓞 K, ∀ v ∈ s, OneStep v δ := by
  choose a ha using (fun v : FinPlace K => v.exists_norm_eq_step_zpow (-1))
  have le (v : FinPlace K) : ‖a v‖ ≤ 1 := by
    rw [ha]
    exact (zpow_lt_one_of_neg₀ v.one_lt_step (by decide : (-1 : ℤ) < 0)).le
  obtain ⟨δ,h⟩ := FinPlace.approx_integer_set s.finite_toSet a (fun v _ => le v)
    (ε := fun v => ‖a v‖) (fun v _ => by rw [ha]; exact zpow_pos v.step_pos _)
  refine ⟨δ,fun v hv => ?_⟩
  have x := h v hv
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm x.ne
  rw [sub_add_cancel,max_eq_right x.le] at e
  exact e.trans (ha v)

theorem order_one (v : FinPlace K) (δ : 𝓞 K) (e : OneStep v δ) :
    Irreducible (embed v δ) := by
  have h : ‖embed v δ‖ = v.step ^ (-1 : ℤ) := e
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  ext x
  rw [Local.mem_maximalIdeal_iff_norm, Local.mem_span_iff_norm_le, h]
  constructor
  · intro lt
    by_cases z : (x : v.place.Completion) = 0
    · change ‖(x : v.place.Completion)‖ ≤ _
      rw [z,norm_zero]
      exact (zpow_pos v.step_pos _).le
    obtain ⟨m,hm⟩ := v.norm_eq_step z
    change ‖(x : v.place.Completion)‖ < 1 at lt
    change ‖(x : v.place.Completion)‖ ≤ _
    rw [hm] at lt ⊢
    have neg : m < 0 := by
      apply (zpow_right_strictMono₀ v.one_lt_step).lt_iff_lt.mp
      rwa [zpow_zero]
    exact (zpow_le_zpow_iff_right₀ v.one_lt_step).mpr (by omega)
  · exact fun hx => hx.trans_lt (zpow_lt_one_of_neg₀ v.one_lt_step (by decide))

def actual (s : Finset (FinPlace K)) {b : ℕ} (hb : 0 < b)
    (δ : 𝓞 K) (h : ∀ v ∈ s, OneStep v δ) : Sites (𝓞 K) (↥s) b where
  pos := hb
  delta := δ
  R v := IntegersAt v.val
  σ v := embed v.val
  unitStep v := order_one v.val δ (h v.val v.property)
  finite v := inferInstanceAs (Finite (Local.res v.val.place.Completion))

end
end Erdos366.RingGate
