import SK222Carry
import SK221Band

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

/-- Throughout any finite run of failed high bands of the original
symmetric block, the exceptional line is fixed. -/
theorem persistence222 (hn : 0 < n) (he : Even n) (hT : Wdata x y T)
    (hD : partition d D) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (heps : (n:ℝ)*ε < η/2) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      let ρ := Real.exp δ
      let F := fun j : ℕ => boxes221 d T D σ (ρ^j) ρ
      let R := fun j : ℕ => ρ^j * (-(2:ℝ)/3+ε)
      let L := fun j : ℕ => line183 (F j) (R j)
      ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, (∀ t ∈ Set.Icc j (j+k),
        ¬ atBand d T D none σ η ρ t) →
        L j = L (j+k) ∧ ∃ z : Row E, z ≠ 0 ∧
          z ∈ rowBall183 (F (j+k)) (ρ^(j+k) * (-(2:ℝ)/3 - ε/2)) ∧ L j = E ∙ z := by
  obtain ⟨a,ha,h⟩ := failedBand221 d T D σ hn he hT hD hη hε heps
  obtain ⟨b,hb,u⟩ := carry222 d T D σ hT hε
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro δ hδ ρ F R L
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((h δ ⟨hδ.1,lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩).and
      (u δ ⟨hδ.1,lt_of_lt_of_le hδ.2 (min_le_right _ _)⟩))
  filter_upwards [eventually_ge_atTop N] with j hj
  intro k hf
  have bad (i : ℕ) (hi : i ≤ k) :=
    (hN (j+i) (hj.trans (Nat.le_add_right j i))).1
      (hf (j+i) ⟨Nat.le_add_right j i,Nat.add_le_add_left hi j⟩)
  have same (i : ℕ) (hi : i ≤ k) : L j = L (j+i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨c,hc,hcarry⟩ := (hN (j+i) (hj.trans (Nat.le_add_right j i))).2
      have hi' := Nat.le_of_succ_le hi
      exact (ih hi').trans (persist183 (bad i hi') (bad (i+1) hi) hc hcarry)
  refine ⟨same k le_rfl,?_⟩
  rw [same k le_rfl]
  exact bad k le_rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.persistence222
