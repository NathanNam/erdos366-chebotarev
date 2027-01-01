import SK1721End
import SK1709End
import SK1703End
import SK1710End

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
set_option maxHeartbeats 1200000
set_option maxRecDepth 17500

theorem residueTyped1727 {C : Type} [Fintype C] (v : FinPlace E)
    (r : Readings E C G) (a : Fin r.A) (b : Fin (batch G)) (ρ : C → rf186 v) :
    r.env.Typed r.out
      (fun y => ∑ x, ρ x * residueMap v (signal r a b (ident1615 E C x) y)) := by
  intro y y' e
  refine sum_congr rfl fun x _ => ?_
  rw [typed1721 r a b (ident1615 E C x) e]

theorem endpoints1727 {X₀ Y₀ : Type} [Fintype X₀] [Fintype Y₀] {m : ℕ}
    {v v₀ : FinPlace E} {κ : ℝ} (Z : ScaledModel v₀ κ)
    (pr : Finset Nat.Primes) (l : ℕ)
    (u : Readings E (Letters X₀ Y₀ ⊕ Extra X₀) G) (a : Fin u.A) (β : Fin (batch G))
    {M : Matrix (Fin m) (Letters X₀ Y₀) (𝓞 E)}
    {R : Matrix (Fin m) (Fin m) (𝓞 E)} {U : Matrix (Fin m) (Extra X₀) (𝓞 E)}
    {H : ℝ} {h : Fin m → ℝ} {j : Fin m}
    {b : Module.Basis (Fin m) (rf186 v) (Fin m → rf186 v)} {w : Fin m → ℝ}
    (hs : attached1653 v M R U H h j b w) (i : Fin m) :
    let X := fun x : Letters X₀ Y₀ =>
      signal u a β (ident1615 E (Letters X₀ Y₀ ⊕ Extra X₀) (Sum.inl x))
    let Y := fun y : Extra X₀ =>
      signal u a β (ident1615 E (Letters X₀ Y₀ ⊕ Extra X₀) (Sum.inr y))
    let A := common1616 R U M
    let hf := Sum.elim h (fun _ : Extra X₀ => H)
    let hr := Sum.elim (fun i => H-h i) (fun _ : Extra X₀ => 0)
    let V := fun z => ∑ k, b i k * residueMap v (row1702 (R*M) U X Y k z)
    Read.tap (up (u.floor a + w i)) (fun _ => V) ≤
      (base u pr l + extension u A hf).read Z ∧
    Read.tap (up (u.floor a + (H-h i))) (fun _ => V) ≤
      (base u pr l + extension u A hr).read Z := by
  intro X Y A hf hr V
  have hc := common1709 R U M u a β
  refine residueEndpoints1703 Z hs X Y (u.floor a)
    ((base u pr l + extension u A hf).read Z)
    ((base u pr l + extension u A hr).read Z) ?_ ?_ ?_ i
  · intro k
    have g := literal1721 u pr l Z (common1616 R U M) hf a β (Sum.inl k)
    rw [hc.1 k] at g
    exact g
  · intro y
    have g := literal1721 u pr l Z (common1616 R U M) hf a β (Sum.inr y)
    rw [hc.2 y] at g
    exact g
  · intro k
    have g := literal1721 u pr l Z (common1616 R U M) hr a β (Sum.inl k)
    rw [hc.1 k] at g
    exact g

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.residueTyped1727
#print axioms Erdos366.Skeleton.Neutral.endpoints1727
