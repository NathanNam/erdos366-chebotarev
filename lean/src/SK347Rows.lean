import SK343End
import SK328End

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


open Erdos366.Skeleton.ShortRows Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Read366 Station
variable {M j k : ℕ} (T : Slots E M)
set_option maxHeartbeats 2400000

theorem scalars347 (h : ∀ i, LabelProfile T (d.scalar i))
    (F : Family E) (D : Mesh) (hD : partition d D) {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∀ᶠ j : ℕ in atTop, ∀ i : S, ∀ σ : Gal(E/ℚ),
      atBand d F D (some i) σ η (Real.exp δ) j := by
  choose a ha H using fun i => labels321 d T D i F hD (h i) hη
  have he : ∀ᶠ u : ℝ in 𝓝 0, ∀ i, u < a i := eventually_all.mpr (fun i => gt_mem_nhds (ha i))
  obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨b,hb,fun δ hδ => eventually_all.mpr fun i => H i δ ⟨hδ.1,?_⟩⟩
  exact hb' (by simpa [Real.dist_eq,abs_of_pos hδ.1] using hδ.2) i

theorem rows347 (h : ∀ i, LabelProfile T (d.scalar i))
    {A : ℤ} {Z u : E} (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) (ha : x/y = (1-u)/(Z-Z^2*u))
    (hn : 0 < n) (he : Even n) (hx : Nonrational x y)
    (F : Family E) (hw : Wdata x y F) (hs : SlotStable x y F)
    (D : Mesh) (hD : partition d D) (i : Option S) (σ : Gal(E/ℚ)) (η : ℝ) (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∃ gap : ℕ,
      ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap), 0 < t ∧
        atBand d F D i σ η (Real.exp δ) t := by
  cases i with
  | none => exact symmetric318 d F D σ hA hz hu ha hn he hx hw hs hD hη
  | some i =>
    obtain ⟨a,ha',H⟩ := scalars347 d T h F D hD hη
    refine ⟨a,ha',fun δ hδ => ⟨0,?_⟩⟩
    filter_upwards [H δ hδ,eventually_gt_atTop 0] with j hj hp
    exact ⟨j,⟨le_rfl,le_rfl⟩,hp,hj i σ⟩

theorem usable347 (h : ∀ i, LabelProfile T (d.scalar i))
    (hn : 0 < n) (he : Even n) (hd : d.Regular) (hb : d.WithinBudget) :
    usable319 x y := by
  refine ⟨n,hn,he,P,S,L,inferInstance,inferInstance,inferInstance,d,hd,hb,?_⟩
  intro b _ i σ _ η hη
  exact automatic328 d T b.family hd i (h i) σ hη


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scalars347
#print axioms Erdos366.Skeleton.Neutral.rows347
#print axioms Erdos366.Skeleton.Neutral.usable347
