import SK1616End
import SK1617End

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


open WindowPrice
open scoped NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 970000
set_option maxRecDepth 11500
variable {C D : Type} [Fintype C] [Fintype D] {N : ℕ}
  (r : Readings E (C ⊕ D) G)
  (R : Matrix (Fin N) (Fin N) (𝓞 E))
  (U : Matrix (Fin N) D (𝓞 E)) (M : Matrix (Fin N) C (𝓞 E))
  (H : ℝ) (h : Fin N → ℝ)

theorem literalFront1618 (hr : ∀ i j, i < j → R i j = 0) (hn : ∀ i, R i i ≠ 0)
    (ha : Antitone h) (hh : ∀ i, h i ≤ H)
    {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) :
    let k := Sum.elim h (fun _ : D => H)
    (extension r (pad232 (Equiv.refl (C ⊕ D)) M) k).read Z =
      (extension r (common1616 R U M) k).read Z := by
  intro k
  apply le_antisymm
  · refine dominates1617 r _ _ _ _ Z ?_
    rintro (i|b) x y eq
    · have hpre := (prefix1616 R U M hr hn i x y).mpr
        ⟨fun c => eq (.inr c) (hh i), fun j hj => eq (.inl j) (ha hj)⟩
      exact hpre.2 i le_rfl
    · have hb := eq (.inr b) le_rfl
      rw [act1616 R U M x, act1616 R U M y] at hb
      exact hb
  · refine dominates1617 r _ _ _ _ Z ?_
    rintro (i|b) x y eq
    · have hpre := (prefix1616 R U M hr hn i x y).mp
        ⟨fun c => eq (.inr c) (hh i), fun j hj => eq (.inl j) (ha hj)⟩
      exact hpre.2 i le_rfl
    · rw [act1616 R U M x, act1616 R U M y]
      exact eq (.inr b) le_rfl

theorem frontCost1618 (hr : ∀ i j, i < j → R i j = 0) (hn : ∀ i, R i i ≠ 0)
    (ha : Antitone h) (hh : ∀ i, h i ≤ H)
    (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ) :
    let k := Sum.elim h (fun _ : D => H)
    increment r sys pr l (pad232 (Equiv.refl (C ⊕ D)) M) k =
      increment r sys pr l (common1616 R U M) k := by
  intro k
  have eq : sys.C.cost (base r pr l + extension r (pad232 (Equiv.refl (C ⊕ D)) M) k) =
      sys.C.cost (base r pr l + extension r (common1616 R U M) k) := by
    apply sys.C_transfer.cost_congr
    intro Z
    rw [Test.read_add, Test.read_add, literalFront1618 r R U M H h hr hn ha hh Z]
  rw [increment, increment, eq]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.literalFront1618
#print axioms Erdos366.Skeleton.Neutral.frontCost1618
