import SK649End
import SK692End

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


open Matrix Erdos366.A6 Erdos366.Chain
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι I : Type} [LinearOrder ι] [Fintype ι] (s : Bands ι)
    (e : ι → I) (l h : ι → ℝ)
local notation "ℳ" => Matrix ι ι ℝ
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

theorem link740 (hi : Function.Injective h)
    (hl : ∀ i k, l i < l k → s.p k < s.p i)
    (hh : ∀ i k, h i < h k → s.q k < s.q i) :
    ∃ (b : Link I ι) (L₀ U : ℳ), b.e = e ∧ b.l = h ∧
      b.G = lift648 s.chosenG ∧ b.K = lift648 s.chosenK ∧
      b.L = lift648 L₀ ∧ b.U = lift648 U ∧
      s.admissible s.chosenG s.chosenK L₀ U ∧ s.cost L₀ U = s.P0 ∧
      (∀ i, 0 < L₀ i i) ∧ (∀ i, 0 < U i i) ∧
      (∀ t i, b.L t i ≠ 0 → l i ≤ l t) ∧
      b.G.trace.re ≤ s.cap ∧ ∀ z : ℂ,
        (star (s.x z) ⬝ᵥ b.G *ᵥ s.x z - s.x z ⬝ᵥ b.K *ᵥ s.x z).re = s.r * ‖z‖^2 := by
  obtain ⟨L₀,U,ha,hq,hc,htr,_⟩ := s.witnesses
  have fg := factors648 s ha
  have ha₁ := ha
  obtain ⟨_,_,_,_,_,_,hu,hl₀,hup,hlo⟩ := ha
  have hU (i k : ι) (hn : lift648 U i k ≠ 0) : h i ≤ h k := by
    by_contra! hx
    apply hn
    change (U i k : ℂ) = 0
    rw [hup i k (Or.inl (hh k i hx)),Complex.ofReal_zero]
  let b : Link I ι := ⟨e,h,lift648 U,lift648 L₀,lift648 s.chosenG,lift648 s.chosenK,
    fg.1,fg.2.1,fg.2.2.1,fg.2.2.2.1,fg.2.2.2.2,hi,hU⟩
  refine ⟨b,L₀,U,rfl,rfl,rfl,rfl,rfl,rfl,ha₁,hc,hl₀,hu,?_,(trace649 s.chosenG).le.trans htr,
    quad649 s hq⟩
  intro t i hn
  by_contra! hx
  apply hn
  change (L₀ t i : ℂ) = 0
  rw [hlo t i (Or.inl (hl t i hx)),Complex.ofReal_zero]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.link740
