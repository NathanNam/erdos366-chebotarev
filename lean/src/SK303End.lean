import SK303Image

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

theorem rowRotations303 (hD : partition d D) {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      runs276 (fun j => 0 < j ∧ ∀ i σ,
        (∃ r, moved303 d D i σ (chosen278 d T D hD i) r) →
          element249 D (port249 d D i σ) η (Real.exp δ) j) := by
  obtain ⟨a,ha,h⟩ := (fixedTuple277 d T D hD).choose_spec η hη
  refine ⟨a,ha,fun δ hδ => ?_⟩
  have hr := Real.one_lt_exp_iff.mpr hδ.1
  obtain ⟨N,hN⟩ := eventually_atTop.mp (resonant303 (E:=E) D hr)
  obtain ⟨gap,hg⟩ := h δ hδ
  refine ⟨gap,fun B W => ?_⟩
  obtain ⟨t,ht,ht'⟩ := hg (max B N) W
  refine ⟨t,le_trans (le_max_left ..) ht,fun j hj => ?_⟩
  obtain ⟨k,hk,hk',hall⟩ := ht' j hj
  refine ⟨k,hk,hk',fun i σ he => ?_⟩
  obtain ⟨r,hrot⟩ := he
  exact image303 d D i σ _ hD hr k hrot
    (hN k ((le_max_right ..).trans (ht.trans (hj.1.trans hk.1))))
    ((direct249 d T D i _ hD hr k).mpr (hall i))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rowRotations303
