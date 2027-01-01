import SK1727Base
import SK1725End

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


open Erdos366.BatchGate Erdos366.RingGate Finset
open Global366.GainLink.Packet WindowPrice
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000
local notation "Y₀" => Extra (Padded d)
local notation "N" => Count d
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀
local notation "D₁" => blank1593 d Y₀
local notation "j₁" => spare1595 d Y₀
local notation "e₁" => Equiv.symm (Equiv.sumAssoc (Padded d) (Tail (Padded d) (Coord n S)) Y₀)

theorem residue1727 {v v₀ : FinPlace E} {κ : ℝ} (Z : ScaledModel v₀ κ)
    (pr : Finset Nat.Primes) (l : ℕ) (p : Plan D₁ G) (α : Fin p.A) (β : Fin (batch G))
    {M : Rows d} {R : Matrix (Fin N) (Fin N) (𝓞 E)} {U : Matrix (Fin N) Y₀ (𝓞 E)}
    {H : ℝ} {h : Fin N → ℝ} {j : Fin N}
    {b : Module.Basis (Fin N) (rf186 v) (Fin N → rf186 v)} {w : Fin N → ℝ}
    (hs : attached1653 v M R U H h j b w) (i : Fin N) (hi : 0 ≤ h i) :
    let u := restrictTo D₁ p j₁
    let x₁ := restrictTo D₁ p (j₁ ∘ fun c : Padded d => e₁ (Sum.inl c))
    let r := restrictTo D₁ p (j₁ ∘ fun c : U₀ => e₁ (Sum.inr c))
    let σ := isolate232 D₁ p j₁ e₁
    let A := common1616 R U M
    let hf := Sum.elim h (fun _ : Y₀ => H)
    let hr := Sum.elim (fun i => H-h i) (fun _ : Y₀ => 0)
    let B := appendCols ((R*M).submatrix id (Sum.inr : Tail (Padded d) (Coord n S) → _)) U
    let ρ := Matrix.of fun k y => ∑ t, b k t * residueMap v (B t y)
    let Q := fun z : ℝ => (Read.tap (up (r.floor α + H/2 + z))
      (fun _ y => ∑ c : U₀, ρ i c * residueMap v (signal r α β (ident1615 E U₀ c) y)) :
      Read Z.series (fun _ => r.env))
    ∀ L₁ : Read Z.series (fun _ => u.env),
      Nonempty (Attachment1724 u.env x₁.env r.env σ
        (L₁ ⊔ (base u pr l + extension u A hf).read Z)
        ((base u pr l + extension u A hr).read Z) (Q ((w i - h i)/2))) := by
  intro u x₁ r σ A hf hr B ρ Q L₁
  let X := fun x : Alphabet d => signal u α β (ident1615 E (Alphabet d ⊕ Y₀) (Sum.inl x))
  let Y := fun y : Y₀ => signal u α β (ident1615 E (Alphabet d ⊕ Y₀) (Sum.inr y))
  let C : Matrix (Fin N) (Padded d) (𝓞 E) :=
    (R*M).submatrix id (Sum.inl : Padded d → Alphabet d)
  let ℓ := fun c : Padded d => ∑ k, b i k * residueMap v (C k c)
  let yl := fun z : x₁.Ω => ∑ c, ℓ c * residueMap v (signal x₁ α β (ident1615 E (Padded d) c) z)
  let yr := fun z : r.Ω => ∑ c : U₀, ρ i c * residueMap v (signal r α β (ident1615 E U₀ c) z)
  let out := fun z : u.Ω => ∑ k, b i k * residueMap v (row1702 (R*M) U X Y k z)
  have localσ : u.env.Local (x₁.env.prod r.env) σ :=
    fun I z z' he => (isolateEnv232 D₁ p j₁ e₁ I z z').mp he
  have divide : ∀ z, out z = yl (σ z).1 + yr (σ z).2 := by
    intro z
    have cut := (isolated1709 d p R U M α β).2.2.1
    refine Eq.trans (congrArg (fun f : Fin N → 𝓞 E => ∑ k, b i k * residueMap v (f k))
      (funext fun k => cut k z)) ?_
    exact residueSplit1710 C B
      (fun c => signal x₁ α β (ident1615 E (Padded d) c) (σ z).1)
      (fun c => signal r α β (ident1615 E U₀ c) (σ z).2) v (b i)
  have eh := endpoints1727 Z pr l u α β hs i
  exact residue1725 (a:=r.floor α) (I:=r.out) Z
    (L₁ ⊔ (base u pr l + extension u A hf).read Z)
    ((base u pr l + extension u A hr).read Z)
    localσ hi (hs.1 i).2.1 (hs.1 i).2.2.1 yl yr out
    (residueTyped1727 v x₁ α β ℓ) (residueTyped1727 v r α β (ρ i)) divide
    (eh.1.trans le_sup_right) eh.2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.residue1727
