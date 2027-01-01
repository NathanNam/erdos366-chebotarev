import SK278Pressure
import SK278Align
import SK278Unique
import SK277Select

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


open OAI.NumberTheory.Beal.NeutralSubstitution Global366.SymStep
open Erdos366.Skeleton.ShortRows Erdos366.DMap Global366.GainLink.Packet
open OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))


/-- If the weaker short-row property fails, a single conjugate point
is the only possible excess on arbitrarily long solid runs, with
one label fixed even before choosing arbitrarily small widths. -/
theorem culprit278 (hn : 0 < n) (he : Even n) (hx : Nonrational x y)
    (hT : Wdata x y T) (hst : Global366.GainLink.SlotStable x y T)
    (hD : partition d D) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (heps : (n:ℝ)*ε < η/2)
    (hno : ¬ ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      runs276 (fun j => 0 < j ∧ atBand d T D none σ η (Real.exp δ) j)) :
    ∃ g : Gal(E/ℚ),
      (∀ r : Gal(E/ℚ), r (x/y) = x/y → r (g (x/y)) = g (x/y)) ∧
      ∀ b : ℝ, 0 < b → ∃ δ ∈ Set.Ioo 0 b,
      let ρ := Real.exp δ
      ∀ B L : ℕ, ∃ t ≥ B, ∀ j ∈ Set.Icc t (t+L),
        ρ^j*(2/3 + flagMass T/2 + ε/8) < matching223 x y (g x) (g y) D (ρ^j) ρ ∧
        (∀ u : Gal(E/ℚ), u (x/y) ≠ g (x/y) →
          matching223 x y (u x) (u y) D (ρ^j) ρ ≤ ρ^j*(2/3 + flagMass T/2 + ε/8)) ∧
        ¬element249 D (off249 x y D g) (ε/16) ρ j := by
  obtain ⟨a,ha,A⟩ := run225 d T D σ hn he hx hT hst hD hη hε heps
  let P := fun (g : Gal(E/ℚ)) (δ _ : ℝ) =>
    let ρ := Real.exp δ
    ∀ B L : ℕ, ∃ t ≥ B, ∀ j ∈ Set.Icc t (t+L), ρ^j*(2/3 + flagMass T/2 + ε/8) < matching223 x y (g x) (g y) D (ρ^j) ρ
  have hp : ∀ b : ℝ, 0 < b → ∃ g δ z, δ ∈ Set.Ioo 0 b ∧ z ∈ Set.Ioo 0 b ∧ P g δ z := by
    intro b hb
    have hf : ¬∀ δ ∈ Set.Ioo 0 (min a b),
        runs276 (fun j => 0 < j ∧ atBand d T D none σ η (Real.exp δ) j) :=
      fun h => hno ⟨min a b,lt_min ha hb,h⟩
    push Not at hf
    obtain ⟨δ,hδ,hbad⟩ := hf
    obtain ⟨K,hK⟩ := A δ ⟨hδ.1,hδ.2.trans_le (min_le_left _ _)⟩
    obtain ⟨g,hg⟩ := escape278 hK hbad
    have hb' : δ ∈ Set.Ioo 0 b := ⟨hδ.1,hδ.2.trans_le (min_le_right _ _)⟩
    exact ⟨g,δ,δ,hb',hb',hg⟩
  obtain ⟨g,hg⟩ := freeze277 P hp
  refine ⟨g,?_,?_⟩
  · obtain ⟨δ,_,hδ,_,hs⟩ := hg 1 one_pos
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (pressure278 d T D hn he hx hT hD (Real.one_lt_exp_iff.mpr hδ.1) hε)
    obtain ⟨t,ht,h⟩ := hs N 0
    exact (hN t ht g (h t ⟨le_rfl,le_rfl⟩)).1
  intro b hb
  obtain ⟨δ,_,hδ,_,hs⟩ := hg b hb
  refine ⟨δ,hδ,?_⟩
  intro ρ B L
  have hr : 1 < ρ := Real.one_lt_exp_iff.mpr hδ.1
  obtain ⟨N,hN⟩ := eventually_atTop.mp (pressure278 d T D hn he hx hT hD hr hε)
  have hm : 0 < flagMass T / 2 + ε / 8 := by linarith [flagMass_nonneg hT]
  obtain ⟨M,hM⟩ := eventually_atTop.mp (unique278 d D hn he hx.1 hD hr hm)
  obtain ⟨t,ht,h⟩ := hs (max B (max N M)) L
  refine ⟨t,(max_le_iff.mp ht).1,fun j hj => ?_⟩
  obtain ⟨hn',hm'⟩ := max_le_iff.mp ((max_le_iff.mp ht).2.trans hj.1)
  refine ⟨h j hj,?_,(hN j hn' g (h j hj)).2⟩
  intro u hu
  exact le_of_not_gt (fun h' => hu (hM j hm' u g (by rw [← add_assoc]; exact h')
    (by rw [← add_assoc]; exact h j hj)))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.culprit278
