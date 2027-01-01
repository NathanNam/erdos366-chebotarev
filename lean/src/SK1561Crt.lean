import SK1561Fibre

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


open IsDedekindDomain
set_option maxRecDepth 2900
set_option maxHeartbeats 260000

omit [IsGalois ℚ E] in
theorem crt1561 {B : Type} [Fintype B] (f : B → FinPlace E)
    (hf : Function.Injective f) (j : ℕ) (y : (g : B) → 𝓞 E ⧸ (f g).asIdeal ^ j) :
    ∃ z : 𝓞 E, ∀ g, Ideal.Quotient.mk ((f g).asIdeal ^ j) z = y g := by
  let V := fun g => (f g).asIdeal ^ j
  have hc : Pairwise (fun g h => IsCoprime (V g) (V h)) := by
    intro g h gh
    exact (HeightOneSpectrum.isCoprime_of_ne _ _ (hf.ne gh)).pow
  exact Ideal.pi_quotient_surjective (I := V) hc y

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.crt1561
