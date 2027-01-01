import SK354Matrix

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component
open Finset
set_option maxHeartbeats 1500000
variable (x y c z : E) (g : Aut E) (U : S → S → Prop)
  (w : S → S → ℕ) (L : P → Coord n S → E) (τ : E →ₐ[ℚ] ℂ)

omit [IsGalois ℚ E] [Fintype P] in
theorem scalarMix354 {J : Type} [Fintype J] (t : J → Test354 E n P S)
    (r : J → S → S) :
    ∃ w : S → S → ℕ, (∀ b i, w b i ≤ 2 * Fintype.card J) ∧
      ∀ j, let p := t j
      ‖p.τ (rawDet (first354 U (r j) ∘ L) x y c z p.g p.q p.o p.b p.e)‖ ≤
        ‖p.τ (rawDet (mix354 U w ∘ L) x y c z p.g p.q p.o p.b p.e)‖ := by
  obtain ⟨v,hv,h⟩ := minors351 (U:=fun j => Id354 (t j)) (fun j => col354 (t j))
    (fun j => at354 x y c z (first354 U (r j) ∘ L) (t j))
    (fun j => options354 U L (t j)) (fun j => inj354 (t j)) r
    (fun j => reference354 x y c z U L (t j) (r j))
  refine ⟨v,hv,fun j => ?_⟩
  have hh := h j
  rw [mixRead354 x y c z U v L (t j) (r j),det354,det354] at hh
  exact hh

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scalarMix354
