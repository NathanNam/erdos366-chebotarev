import SK355Change
import SK354End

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
theorem select355 {J : Type} [Fintype J]
    (t : J → Test354 E n P S) (r : J → Equiv.Perm S)
    (hr : ∀ j i, U i (r j i))
    (o : J → Coord n S → ℕ) (ho : ∀ j i, (t j).o i = o j (relabel355 (r j) n i))
    (e : ∀ j, Pairing (t j).q (o j) (t j).b) :
    ∃ w : S → S → ℕ, (∀ b i, w b i ≤ 2 * Fintype.card J) ∧
      ∀ j, let p := t j
      ‖p.τ (rawDet L x y c z p.g p.q (o j) p.b (e j))‖ ≤
        ‖p.τ (rawDet (mix354 U w ∘ L) x y c z p.g p.q p.o p.b p.e)‖ := by
  obtain ⟨v,hv,h⟩ := scalarMix354 x y c z U L t (fun j => r j)
  refine ⟨v,hv,fun j => ?_⟩
  have hh := h j
  dsimp only at hh
  exact (absolute355 x y c z (t j).g U L (t j).τ (r j) (hr j) (ho j) (e j) (t j).e).ge.trans hh

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.select355
