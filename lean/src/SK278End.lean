import SK278Off
import SK278Culprit
import SK277End
import SK276End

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


/-- This one label per scalar block has already been supplied by 277. -/
def chosen278 (hD : partition d D) : S → Gal(E/ℚ) :=
  (fixedTuple277 d T D hD).choose

/-- Two remaining scalar element requirements for the selected route. -/
def elements278 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, Nonrational x y → ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n) (hd : d.Regular) (b : Stage d), inputs d b →
    (∀ i σ, σ ≠ chosen278 d b.family d.mesh (partition184 d hd) i →
      ∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
        runs276 (fun j => 0 < j ∧ element249 d.mesh (port249 d d.mesh i σ) η (Real.exp δ) j)) ∧
    (∀ θ : ℝ, 0 < θ → ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      ∃ L : ℕ, ∀ B W : ℕ, ∃ t ≥ B, ∀ j ∈ Set.Icc t (t+W), ∀ g : Gal(E/ℚ),
        (∀ r : Gal(E/ℚ), r (x/y) = x/y → r (g (x/y)) = g (x/y)) →
          ∃ k ∈ Set.Icc j (j+L), element249 d.mesh (off249 x y d.mesh g) θ (Real.exp δ) k)

theorem rows278 (H : elements278) : separate276 := by
  intro K _ _ _ hi a b hab m hm he P S L _ _ _ D hD z hz i σ η hη
  obtain ⟨hs,ho⟩ := H K hi a b hab m hm he P S L D hD z hz
  have hd := partition184 D hD
  cases i with
  | none =>
    let ε := η / (4*m)
    have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
    have hε : 0 < ε := by unfold ε; positivity
    have heps : (m:ℝ)*ε < η/2 := by
      unfold ε
      rw [show (m:ℝ)*(η/(4*m)) = η/4 by field_simp]
      linarith
    obtain ⟨p,hp,ha⟩ := offRuns278 D z.family D.mesh σ hm he hab hz.1 hz.2.1 hd hη hε heps
    obtain ⟨q,hq,hb⟩ := ho (ε/16) (by positivity)
    exact ⟨min p q,lt_min hp hq,fun δ hδ =>
      ha δ ⟨hδ.1,hδ.2.trans_le (min_le_left ..)⟩
        (hb δ ⟨hδ.1,hδ.2.trans_le (min_le_right ..)⟩)⟩
  | some i =>
    by_cases hc : σ = chosen278 D z.family D.mesh hd i
    · subst σ
      obtain ⟨p,hp,ha⟩ := (fixedTuple277 D z.family D.mesh hd).choose_spec η hη
      refine ⟨p,hp,fun δ hδ => ?_⟩
      obtain ⟨g,hg⟩ := ha δ hδ
      refine ⟨g,fun B W => ?_⟩
      obtain ⟨t,ht,h⟩ := hg B W
      refine ⟨t,ht,fun j hj => ?_⟩
      obtain ⟨k,hk,hpos,hall⟩ := h j hj
      exact ⟨k,hk,hpos,hall i⟩
    obtain ⟨p,hp,ha⟩ := hs i σ hc η hη
    refine ⟨p,hp,fun δ hδ => ?_⟩
    obtain ⟨g,hg⟩ := ha δ hδ
    refine ⟨g,fun B W => ?_⟩
    obtain ⟨t,ht,h⟩ := hg B W
    refine ⟨t,ht,fun j hj => ?_⟩
    obtain ⟨k,hk,hpos,helem⟩ := h j hj
    exact ⟨k,hk,hpos,(direct249 D z.family D.mesh i σ hd
      (Real.one_lt_exp_iff.mpr hδ.1) k).mp helem⟩

theorem selected278 (H : elements278) : selected88 :=
  fromIntervals276 (rows278 H)

theorem upward4Elements (hc : selected74) (hr : elements278)
    (ho : EachStage (@Old)) (scan : Erdos366Paper.HypothesisB) :
    Erdos366.Register.s8_5 ∧ SeriesConverges ∧ ImaginaryStableSlack 0.051 ∧
      Erdos366Paper.HypothesisA 0.051 ∧ Erdos366Paper.NoSolution :=
  upward4Selected hc (selected278 hr) ho scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.chosen278
#print axioms Erdos366.Skeleton.Neutral.elements278
#print axioms Erdos366.Skeleton.Neutral.rows278
#print axioms Erdos366.Skeleton.Neutral.selected278
#print axioms Erdos366.Skeleton.Neutral.upward4Elements
