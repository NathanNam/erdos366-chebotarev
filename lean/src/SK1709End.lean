import SK1640End
import SK1702Row
import SK1690Column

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


open Finset Global366.GainLink.Packet
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000

theorem expand1709 {C : Type} [Fintype C] (u : Readings E C G)
    (a : Fin u.A) (b : Fin (batch G)) (m : C → 𝓞 E) (z : u.Ω) :
    signal u a b m z = ∑ x, m x * signal u a b (ident1615 E C x) z := by
  simp only [column1690,mul_sum]
  unfold signal
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem common1709 {C D : Type} [Fintype C] [Fintype D] {n₀ : ℕ}
    (R : Matrix (Fin n₀) (Fin n₀) (𝓞 E))
    (U : Matrix (Fin n₀) D (𝓞 E)) (M : Matrix (Fin n₀) C (𝓞 E))
    (u : Readings E (C ⊕ D) G) (a : Fin u.A) (b : Fin (batch G)) :
    let X := fun x : C => signal u a b (ident1615 E (C ⊕ D) (Sum.inl x))
    let Y := fun y : D => signal u a b (ident1615 E (C ⊕ D) (Sum.inr y))
    (∀ i, signal u a b (common1616 R U M (Sum.inl i)) = row1702 (R*M) U X Y i) ∧
    (∀ y, signal u a b (common1616 R U M (Sum.inr y)) = Y y) := by
  intro X Y
  constructor
  · intro i
    funext z
    rw [expand1709,Fintype.sum_sum_type]
    rfl
  · intro y
    have h : common1616 R U M (Sum.inr y) = ident1615 E (C ⊕ D) (Sum.inr y) := by
      funext c
      cases c <;> simp [common1616,ident1615,Matrix.one_apply]
    rw [h]

theorem divide1709 (p : Plan d G) {C D I : Type} [Fintype C] [Fintype D] [Fintype I]
    (j : I → Alphabet d) (e : C ⊕ D ≃ I) (a : Fin p.A) (b : Fin (batch G))
    (m : I → 𝓞 E) (z : (restrictTo d p j).Ω) :
    let x₁ := restrictTo d p (j ∘ fun x : C => e (Sum.inl x))
    let r := restrictTo d p (j ∘ fun y : D => e (Sum.inr y))
    let σ := isolate232 d p j e z
    signal (restrictTo d p j) a b m z =
      (∑ x : C, m (e (Sum.inl x)) * signal x₁ a b (ident1615 E C x) σ.1) +
      (∑ y : D, m (e (Sum.inr y)) * signal r a b (ident1615 E D y) σ.2) := by
  intro x₁ r σ
  refine Eq.trans (expand1709 (restrictTo d p j) a b m z) ?_
  rw [← Equiv.sum_comp e,Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (sum_congr rfl fun x _ => ?_) (sum_congr rfl fun y _ => ?_)
  · exact congrArg (m (e (.inl x)) * ·)
      ((column1690 (restrictTo d p j) b (e (.inl x)) a z).trans (column1690 x₁ b x a σ.1).symm)
  · exact congrArg (m (e (.inr y)) * ·)
      ((column1690 (restrictTo d p j) b (e (.inr y)) a z).trans (column1690 r b y a σ.2).symm)

local notation "Y₀" => Extra (Padded d)
local notation "N" => Count d
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀
local notation "D₁" => blank1593 d Y₀
local notation "j₁" => spare1595 d Y₀
local notation "e₁" => Equiv.symm (Equiv.sumAssoc (Padded d) (Tail (Padded d) (Coord n S)) Y₀)

theorem isolated1709 (p : Plan D₁ G)
    (R : Matrix (Fin N) (Fin N) (𝓞 E)) (U : Matrix (Fin N) Y₀ (𝓞 E))
    (M : Rows d) (a : Fin p.A) (b : Fin (batch G)) :
    let u := restrictTo D₁ p j₁
    let x₁ := restrictTo D₁ p (j₁ ∘ fun c : Padded d => e₁ (Sum.inl c))
    let r := restrictTo D₁ p (j₁ ∘ fun c : U₀ => e₁ (Sum.inr c))
    let σ := isolate232 D₁ p j₁ e₁
    let X := fun x : Alphabet d => signal u a b (ident1615 E (Alphabet d ⊕ Y₀) (Sum.inl x))
    let Y := fun y : Y₀ => signal u a b (ident1615 E (Alphabet d ⊕ Y₀) (Sum.inr y))
    let A := common1616 R U M
    let B := appendCols ((R*M).submatrix id (Sum.inr : Tail (Padded d) (Coord n S) → _)) U
    (∀ i, signal u a b (A (Sum.inl i)) = row1702 (R*M) U X Y i) ∧
    (∀ y, signal u a b (A (Sum.inr y)) = Y y) ∧
    (∀ i z, row1702 (R*M) U X Y i z =
      (∑ c : Padded d, (R*M) i (Sum.inl c) * signal x₁ a b (ident1615 E (Padded d) c) (σ z).1) +
      (∑ y : U₀, B i y * signal r a b (ident1615 E U₀ y) (σ z).2)) ∧
    (∀ y z, Y y z = signal r a b (ident1615 E U₀ (Sum.inr y)) (σ z).2) := by
  intro u x₁ r σ X Y A B
  obtain ⟨h₁,h₂⟩ := common1709 R U M u a b
  refine ⟨h₁,h₂,?_,?_⟩
  · intro i z
    refine Eq.trans (congrFun (h₁ i) z).symm ?_
    refine Eq.trans (divide1709 D₁ p j₁ e₁ a b (A (.inl i)) z) ?_
    apply congrArg₂ (· + ·) rfl
    refine sum_congr rfl fun y _ => ?_
    cases y <;> rfl
  · intro y z
    exact (column1690 u b (.inr y) a z).trans (column1690 r b (.inr y) a (σ z).2).symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.expand1709
#print axioms Erdos366.Skeleton.Neutral.common1709
#print axioms Erdos366.Skeleton.Neutral.divide1709
#print axioms Erdos366.Skeleton.Neutral.isolated1709
