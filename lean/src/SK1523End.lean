import SK1523Ring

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


open Erdos366.QuotientTerm
open Erdos366.SiteGate Erdos366.FreshGate Erdos366.JointGate Erdos366.RingGate
open Erdos366.AlignGate Erdos366.PacketCosts Erdos366.CascadeGate

omit [IsGalois ℚ E] in
theorem bounds1523 (sys : WindowPrice.System E) (σ : Shape) (R : ℝ) :
    ∀ᶠ g : ℕ in atTop, ∀ (v : FinPlace E) (Z : ScaledModel v 0), Z.testPrice.SameTaps sys.C →
      ∀ (O V : Type) [CommRing O] [Fintype V] (b : ℕ) (A : Sites O V b)
        (m : V → ℕ), (∀ i, 0 < m i) → ∀ B : ℝ, 1 ≤ B → (∀ i, (m i:ℝ) ≤ B) →
        B ≤ (⌈Real.exp ((Real.log g)^2)⌉₊:ℝ) * (g:ℝ)^R →
        ∀ (β : Type) [Fintype β] (tag : β → Sector) (r : β → V → ℕ) (s : Tree β Unit),
          let J := strip 0 ((offset g)^2/2) (by unfold offset; positivity)
          Aligned σ (offset g) J m tag r s →
          ∀ (M : β → Matrix (Fin b) (Fin b) O) (L₀ : β → Set (Fin b → O))
            (hL : Erdos366.RingGate.Labels A M L₀ r) (h : ℝ), 0 ≤ h →
            Erdos366.RingGate.Bounds Z.series σ g J tag s m h B hL := by
  exact uniformRing1523 sys σ R

omit [IsGalois ℚ E] in
theorem pairedRing1523 (sys : WindowPrice.System E) (hp : paired sys) :
    ∃ Z : ScaledModel sys.v₀ 0, Represents sys Z ∧
      (∀ a : WindowPrice.Factor, (Z.scale a.val a.property).testPrice.SameTaps sys.C) ∧
      ∀ (σ : Shape) (R : ℝ), ∀ᶠ g : ℕ in atTop,
        UniformRing sys σ R g ∧
        ∀ (a : WindowPrice.Factor) (O V : Type) [CommRing O] [Fintype V] (b : ℕ) (A : Sites O V b),
          Arithmetic (Z.scale a.val a.property).series σ g R
            (strip 0 ((offset g)^2/2) (by unfold offset; positivity)) A := by
  obtain ⟨_,zoom,v,_,repr,_,hv,ht⟩ := hp
  subst v
  refine ⟨zoom.coldLab sys.v₀,repr,ht,?_⟩
  intro σ R
  filter_upwards [uniformRing1523 sys σ R] with g h
  exact ⟨h,fun a => h sys.v₀ _ (ht a)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bounds1523
#print axioms Erdos366.Skeleton.Neutral.pairedRing1523
