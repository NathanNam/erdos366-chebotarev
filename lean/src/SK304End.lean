import SK304Mean
import SK303Rotate
import SK248Gap
import SK248Necessary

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
open scoped BigOperators
variable (T : Family E) (D : Mesh) (i : S) (σ τ : Gal(E/ℚ))

/-- Equality of conjugacy averages suffices. Individual entries may differ. -/
def matches304 : Prop :=
  ∀ φ : Gal(E/ℚ), ∀ m < D.N,
    entry304 d D i σ φ m = entry304 d D i τ φ m

omit [IsGalois ℚ E] in
theorem equal304 {ρ : ℝ} (hr : 1 < ρ) (j : ℕ)
    (hc : ∀ v : FinPlace E, (∃ m, resonant D (ρ^j) ρ v.resPrime m) →
      ∀ r : Gal(E/ℚ), frob (r • v) = r * frob v * r⁻¹)
    (he : matches304 d D i σ τ) :
    poleSum183 d D i σ (ρ^j) ρ = poleSum183 d D i τ (ρ^j) ρ := by
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨m,hm⟩ := (Set.Finite.mem_toFinset _).mp hp
  have hh (v : PPlace E p.val) := hc v.val (by
    rw [show v.val.resPrime = p from Subtype.ext v.property]
    exact ⟨m,hm⟩)
  have hs := pow_pos (zero_lt_one.trans hr) j
  rw [prime304 d D i σ hs hr p hm hh,prime304 d D i τ hs hr p hm hh]
  exact Finset.sum_congr rfl fun v _ => by rw [he (frob v.val) m hm.1]

theorem common304 (hD : partition d D) {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      runs276 (fun j => 0 < j ∧ ∀ i σ,
        matches304 d D i σ (chosen278 d T D hD i) →
          element249 D (port249 d D i σ) η (Real.exp δ) j) := by
  obtain ⟨a,ha,h⟩ := (fixedTuple277 d T D hD).choose_spec (η/2) (half_pos hη)
  refine ⟨a,ha,fun δ hδ => ?_⟩
  have hr := Real.one_lt_exp_iff.mpr hδ.1
  let ρ := Real.exp δ
  have hlate : ∀ᶠ j : ℕ in atTop, ∀ (i : S) (σ : Gal(E/ℚ)),
      ρ^j * (delta d (some i) - η/2) ≤ poleSum183 d D i σ (ρ^j) ρ →
        atBand d T D (some i) σ η ρ j :=
    eventually_all.mpr fun i => eventually_all.mpr fun σ =>
      close248 d T D i σ hr (half_lt_self hη)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((resonant303 (E:=E) D hr).and hlate)
  obtain ⟨gap,hg⟩ := h δ hδ
  refine ⟨gap,fun B W => ?_⟩
  obtain ⟨t,ht,ht'⟩ := hg (max B N) W
  refine ⟨t,le_trans (le_max_left ..) ht,fun j hj => ?_⟩
  obtain ⟨k,hk,hk',hall⟩ := ht' j hj
  obtain ⟨hc,hb⟩ := hN k ((le_max_right ..).trans (ht.trans (hj.1.trans hk.1)))
  refine ⟨k,hk,hk',fun i σ he => ?_⟩
  apply (direct249 d T D i σ hD hr k).mpr
  apply hb i σ
  rw [equal304 d D i σ _ hr k hc he]
  exact necessary248 d T D i _ hr (hall i)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.matches304
#print axioms Erdos366.Skeleton.Neutral.equal304
#print axioms Erdos366.Skeleton.Neutral.common304
