import SK1727End
import SK1729End
import SK1731End
import SK1677End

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

theorem residueList1734 {v v₀ : FinPlace E} {κ : ℝ} (Z : ScaledModel v₀ κ)
    (pr : Finset Nat.Primes) (l : ℕ) (p : Plan D₁ G) (α : Fin p.A) (β : Fin (batch G))
    {M : Rows d} {R : Matrix (Fin N) (Fin N) (𝓞 E)} {U : Matrix (Fin N) Y₀ (𝓞 E)}
    {H : ℝ} {h : Fin N → ℝ} {j : Fin N}
    {b : Module.Basis (Fin N) (rf186 v) (Fin N → rf186 v)} {w : Fin N → ℝ}
    {ord : U₀ ≃ Fin (Fintype.card U₀)} {r : U₀ → ℝ}
    (hs : attached1653 v M R U H h j b w)
    (hw : sweepList1663 v M R U H h j b w ord r)
    (hh : ∀ i, 0 ≤ h i) :
    let u := restrictTo D₁ p j₁
    let x₁ := restrictTo D₁ p (j₁ ∘ fun c : Padded d => e₁ (Sum.inl c))
    let t := restrictTo D₁ p (j₁ ∘ fun c : U₀ => e₁ (Sum.inr c))
    let σ := isolate232 D₁ p j₁ e₁
    let A := common1616 R U M
    let hf := Sum.elim h (fun _ : Y₀ => H)
    let hr := Sum.elim (fun i => H-h i) (fun _ : Y₀ => 0)
    let a := t.floor α + H/2
    let X := fun c => signal t α β (ident1615 E U₀ c)
    ∀ L₁ : Read Z.series (fun _ => u.env),
    let F := L₁ ⊔ (base u pr l + extension u A hf).read Z
    let Y := (base u pr l + extension u A hr).read Z
    ∃ S : Finset (Curve1731 Z t.env),
      (∀ Q ∈ S, good1731 Z u.env x₁.env t.env σ F Y ((middle1638 t pr l (H/2)).read Z) Q) ∧
      ∀ Y₁, available1731 Z t.env G S Y₁ → ∀ c,
        Read.tap (up a) (fun _ => X c) ≤ Y₁ →
        (∀ z, ord z < ord c → Read.tap (up (a+H/(2*(G:ℝ)^2))) (fun _ => X z) ≤ Y₁) →
        Read.tap (up (a+r c/(G:ℝ)^2)) (fun _ y => residueMap v (X c y)) ≤ Y₁ := by
  intro u x₁ t σ A hf hr a X L₁ F Y
  let B := appendCols ((R*M).submatrix id (Sum.inr : Tail (Padded d) (Coord n S) → _)) U
  let ρ := Matrix.of fun i c => ∑ k, b i k * residueMap v (B k c)
  let gain := fun i => (w i - h i)/2
  let Q := fun (i : Fin N) (z : ℝ) => (Read.tap (up (a + z))
    (fun _ y => ∑ c : U₀, ρ i c * residueMap v (X c y)) :
    Read Z.series (fun _ => t.env))
  let mid := (middle1638 t pr l (H/2)).read Z
  have hgood : ∀ i, 0 < gain i → good1731 Z u.env x₁.env t.env σ F Y mid (gain i, Q i) := by
    intro i _
    exact ⟨residueCurve1729 Z t α β v (ρ i) pr l (hh i) (hs.1 i).2.1 (hs.1 i).2.2.1,
      residue1727 d Z pr l p α β hs i (hh i) L₁⟩
  obtain ⟨s, hs₁, hs₂⟩ := list1731 (G := G) Z u.env x₁.env t.env σ F Y mid gain Q hgood
  refine ⟨s, hs₁, ?_⟩
  intro Y₁ hav c hm he
  exact residue1677 Z hw G X c a Y₁ (fun _ => hm) he (hs₂ Y₁ hav)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.residueList1734
