import SK1616Triangular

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


open scoped NumberField
omit [IsGalois ℚ E] [NumberField E]
variable {C D : Type} {N : ℕ}
  (R : Matrix (Fin N) (Fin N) (𝓞 E))
  (U : Matrix (Fin N) D (𝓞 E)) (M : Matrix (Fin N) C (𝓞 E))

def common1616 : Matrix (Fin N ⊕ D) (C ⊕ D) (𝓞 E) :=
  Matrix.fromBlocks (R*M) U 0 1

variable [Fintype C] [Fintype D]

theorem act1616 (u : C ⊕ D → 𝓞 E) :
    let z := (pad232 (Equiv.refl (C ⊕ D)) M).mulVec u
    (common1616 R U M).mulVec u =
      Sum.elim (R.mulVec (z ∘ Sum.inl) + U.mulVec (z ∘ Sum.inr)) (z ∘ Sum.inr) := by
  dsimp only
  simp only [common1616, padAct232, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
    Matrix.one_mulVec, zero_add, ← Matrix.mulVec_mulVec]
  rfl

theorem prefix1616 (hr : ∀ i j, i < j → R i j = 0) (hn : ∀ i, R i i ≠ 0)
    (i : Fin N) (u v : C ⊕ D → 𝓞 E) :
    let P := pad232 (Equiv.refl (C ⊕ D)) M
    let Q := common1616 R U M
    ((∀ b, P.mulVec u (.inr b) = P.mulVec v (.inr b)) ∧
      ∀ j, j ≤ i → P.mulVec u (.inl j) = P.mulVec v (.inl j)) ↔
    ((∀ b, Q.mulVec u (.inr b) = Q.mulVec v (.inr b)) ∧
      ∀ j, j ≤ i → Q.mulVec u (.inl j) = Q.mulVec v (.inl j)) := by
  dsimp only
  simp only [act1616,Sum.elim_inl,Sum.elim_inr,Pi.add_apply]
  let p := (pad232 (Equiv.refl (C ⊕ D)) M).mulVec
  have m := triangular1616 R hr hn i (p u ∘ Sum.inl) (p v ∘ Sum.inl)
  constructor
  · rintro ⟨h₀,h₁⟩
    have eq : p u ∘ Sum.inr = p v ∘ Sum.inr := funext h₀
    refine ⟨h₀,fun j hj => congrArg₂ (· + ·) (m.mp h₁ j hj) ?_⟩
    exact congrArg (fun z => U.mulVec z j) eq
  · rintro ⟨h₀,h₁⟩
    have eq : p u ∘ Sum.inr = p v ∘ Sum.inr := funext h₀
    refine ⟨h₀,m.mpr (fun j hj => ?_)⟩
    have eq' := h₁ j hj
    rw [show U.mulVec (p u ∘ Sum.inr) j = U.mulVec (p v ∘ Sum.inr) j from
      congrArg (fun z => U.mulVec z j) eq] at eq'
    exact add_right_cancel eq'

theorem injective1616 (hm : Function.Injective M.mulVec)
    (hr : ∀ i j, i < j → R i j = 0) (hn : ∀ i, R i i ≠ 0) :
    Function.Injective (common1616 R U M).mulVec := by
  intro u v he
  have hp : (pad232 (Equiv.refl (C ⊕ D)) M).mulVec u =
      (pad232 (Equiv.refl (C ⊕ D)) M).mulVec v := by
    funext r
    cases r with
    | inl i =>
      have h := (prefix1616 R U M hr hn i u v).mpr
        ⟨fun b => congrFun he (.inr b), fun j _ => congrFun he (.inl j)⟩
      exact h.2 i le_rfl
    | inr b =>
      rw [act1616, act1616] at he
      exact congrFun he (.inr b)
  rw [padAct232,padAct232] at hp
  have hc : (u ∘ Sum.inl) = (v ∘ Sum.inl) := hm (funext fun j => congrFun hp (.inl j))
  funext x
  cases x with
  | inl i => exact congrFun hc i
  | inr b => exact congrFun hp (.inr b)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.common1616
#print axioms Erdos366.Skeleton.Neutral.act1616
#print axioms Erdos366.Skeleton.Neutral.prefix1616
#print axioms Erdos366.Skeleton.Neutral.injective1616
