import SK229Raise
import SK229Batch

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



open WindowPrice
open scoped BigOperators
variable {C D : Type} [Fintype C] [Fintype D] (r : Readings E C G)
  (M : Matrix D C (𝓞 E)) (pr : Finset Nat.Primes) (l : ℕ)

omit [IsGalois ℚ E] in
/-- A single ordering suffices for both clipped sweeps. No sort of
the starting depths is needed. -/
theorem clips229 [Nonempty D] (sys : WindowPrice.System E)
    (v : FinPlace E) (hp : (prior228 r pr l).Pure)
    (u w : Fin r.A × D → ℝ) (H R e c : ℝ)
    {Y : Type} [PartialOrder Y] (key : Fin r.A × D → Y)
    (hk : Function.Injective key) (hu : ∀ i j, key i ≤ key j → u j ≤ u i) :
    let μ := 𝔼 i, u i
    let lo : Fin r.A × D → ℝ := fun _ => μ - radius203 G H
    let hi : Fin r.A × D → ℝ := fun _ => μ + radius203 G H
    let f := value228 r sys pr l M c
    let a : Fin r.A × D → ℝ := fun i => Fintype.card D * w i
    let F := linear203 a 0
    f lo - F lo ≤ Fintype.card D * e →
    F hi - f hi ≤ Fintype.card D * e →
    (∀ ord : cells229 r D ≃ Fin (Fintype.card (cells229 r D)),
      (∀ i j, key i.1 < key j.1 → ord i < ord j) →
      Antitone (fun k => u (ord.symm k).1) →
      step229 r M pr l v ord lo (u ⊔ lo) w R e ∧
      step229 r M pr l v ord (u ⊓ hi) hi w R e) →
    edges203 G H (Fintype.card D * R) (Fintype.card D * e) u f a 0 := by
  intro μ lo hi f a F hl hh steps
  obtain ⟨ord,ho,ha⟩ := batchOrder229 key hk (batch G) u hu
  obtain ⟨h₁,h₂⟩ := steps ord ho ha
  refine ⟨hl,hh,?_,?_⟩
  · exact raise229 r M pr l sys v hp ord lo (u ⊔ lo) w R e c le_sup_right
      (fun _ _ h => sup_le_sup (ha h) le_rfl) h₁
  · exact raise229 r M pr l sys v hp ord (u ⊓ hi) hi w R e c inf_le_right
      (fun _ _ _ => le_rfl) h₂


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.clips229
