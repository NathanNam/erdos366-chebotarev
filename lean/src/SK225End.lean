import SK225Run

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

/-- A bounded gap separately for each conjugate suffices. There need
not be a single band meeting all the directional bounds at once. -/
theorem separate225 (hn : 0 < n) (he : Even n) (hx : Nonrational x y)
    (hT : Wdata x y T) (hst : Global366.GainLink.SlotStable x y T)
    (hD : partition d D) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (heps : (n:ℝ)*ε < η/2) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      let ρ := Real.exp δ
      (∀ g : Gal(E/ℚ), ∃ L : ℕ, ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+L),
        matching223 x y (g x) (g y) D (ρ^t) ρ ≤ ρ^t*(2/3 + flagMass T/2 + ε/8)) →
      ∃ gap : ℕ, ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap),
        0 < t ∧ atBand d T D none σ η ρ t := by
  obtain ⟨a,ha,h⟩ := run225 d T D σ hn he hx hT hst hD hη hε heps
  refine ⟨a,ha,?_⟩
  intro δ hδ ρ hm
  obtain ⟨K,hK⟩ := h δ hδ
  choose L hL using hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_all.mpr hL)
  let B := Finset.univ.sup L
  refine ⟨K+B,?_⟩
  filter_upwards [hK,eventually_ge_atTop N,eventually_gt_atTop 0] with j hj hjN hj0
  by_contra hno
  obtain ⟨g,hg⟩ := hj B (fun t ht hgood =>
    hno ⟨t,⟨ht.1,by rw [← Nat.add_assoc];exact ht.2⟩,hj0.trans_le ht.1,hgood⟩)
  obtain ⟨t,ht,hb⟩ := hN (j+K) (hjN.trans (Nat.le_add_right ..)) g
  have hle : L g ≤ B := Finset.le_sup (f := L) (Finset.mem_univ g)
  exact hb.not_gt (hg t ⟨ht.1,ht.2.trans (Nat.add_le_add_left hle _)⟩)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.separate225
