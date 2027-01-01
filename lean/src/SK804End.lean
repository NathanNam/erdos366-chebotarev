import SK784End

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


open Finset Matrix Erdos366.Register Erdos366.A6 Erdos366.Chain Real
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {k : ℕ} {I : Type} (s : Spacing.Data k)
  (e : Fin k → I) (l u : Fin k → ℝ)
local notation "ℳ" => Matrix (Fin k) (Fin k) ℝ
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

theorem chain804 (hk : 0 < k) {G K L U : ℳ} (ha : s.admissible G K L U)
    (hq : s.quad G K) (hi : Function.Injective u)
    (hl : ∀ i j, l i < l j → s.p j < s.p i)
    (hu : ∀ i j, u i < u j → s.q j < s.q i) :
    ∃ b : Link I (Fin k), b.e = e ∧ b.l = u ∧ b.L = lift648 L ∧ b.U = lift648 U ∧
      (∀ i, 0 < L i i) ∧ (∀ i, 0 < U i i) ∧
      (∀ j i, b.L j i ≠ 0 → l i ≤ l j) ∧ b.G.trace.re = G.trace ∧
      ∀ z : ℂ, (star (s.x z) ⬝ᵥ b.G *ᵥ s.x z - s.x z ⬝ᵥ b.K *ᵥ s.x z).re = s.r * ‖z‖^2 := by
  obtain ⟨b,_,he⟩ := inward784 s hk
  have hb : b.admissible G K L U := by rw [he];exact ha
  have fg := factors648 b hb
  obtain ⟨_,_,_,_,_,_,hU,hL,up,down⟩ := ha
  have hup (i j : Fin k) (hn : lift648 U i j ≠ 0) : u i ≤ u j := by
    by_contra! hx
    apply hn
    change (U i j : ℂ) = 0
    rw [up i j (Or.inl (hu j i hx)),Complex.ofReal_zero]
  let B : Link I (Fin k) := ⟨e,u,lift648 U,lift648 L,lift648 G,lift648 K,
    fg.1,fg.2.1,fg.2.2.1,fg.2.2.2.1,fg.2.2.2.2,hi,hup⟩
  refine ⟨B,rfl,rfl,rfl,rfl,hL,hU,?_,trace649 G,?_⟩
  · intro j i hn
    by_contra! hx
    apply hn
    change (L j i : ℂ) = 0
    rw [down j i (Or.inl (hl j i hx)),Complex.ofReal_zero]
  intro z
  have heq := congrArg Complex.re (hq z)
  rw [Complex.sub_re,Complex.ofReal_re,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.ofReal_re] at heq
  change (star (s.x z) ⬝ᵥ lift648 G *ᵥ s.x z - s.x z ⬝ᵥ lift648 K *ᵥ s.x z).re = _
  rw [dot649,dot649,Complex.sub_re]
  exact heq

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.chain804
