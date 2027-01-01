import SK1661End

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


open WindowPrice Global366.GainLink.Packet Erdos366.Raise
open scoped BigOperators NumberField
set_option maxHeartbeats 1150000
set_option maxRecDepth 13000
omit [IsGalois ℚ E]
variable {C D A B J K : Type} [Fintype C] [Fintype D] [Fintype A] [Fintype B]
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype K]
    (r : J → Readings E C G) (t : Readings E D G) (pr : Finset Nat.Primes) (l : ℕ)
    {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
    (M : J → Matrix A C (𝓞 E)) (h : A → ℝ) (R : J → Matrix B C (𝓞 E)) (k : B → ℝ)
    (s : ℝ) (owner : K → J) (Q : K → ℝ → Read Z.series (fun _ => t.env)) (δ : K → ℝ)

theorem charged1713 (ε : ℝ) (hn : ∀ j, normalizer (r j) = normalizer t) :
    let Y := (middle1638 t pr l s).read Z
    (∀ j, ((middle1638 (r j) pr l s).read Z).cost +
      ((Y ⊔ (Finset.univ.filter (fun i => owner i = j)).sup (fun i => Q i (δ i))).cost - Y.cost) ≤
      (1/2 : ℝ) • (((base (r j) pr l + extension (r j) (M j) h).read Z).cost +
        ((base (r j) pr l + extension (r j) (R j) k).read Z).cost) + Asymptotic.const Z.U ε) →
    (∀ i, Q i 0 ≤ Y) →
    (∀ i, ∀ θ ∈ Set.Icc (0:ℝ) 1, ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1,
      Segment Z θ (Q i (a * δ i)) (Q i (b * δ i))
        (Q i (Erdos366.Raise.mix θ (a * δ i) (b * δ i)))) →
    let W := Finset.univ.sup (fun i => Q i (δ i / (Fintype.card J:ℝ)))
    ∀ (w V price η : ℝ) (Δ : J → ℝ),
      Asymptotic.const Z.U (normalizer t * w - price) ≤ (Y ⊔ W).cost - Y.cost →
      (price+ε) / normalizer t ≤ V - ((∑ j, Δ j)/(Fintype.card J:ℝ) - η)/2 →
      (∑ j, Δ j) - (Fintype.card J:ℝ)*η ≤ ∑ j, (charge1646 Z.testPrice (r j) pr l (M j) h +
        charge1646 Z.testPrice (r j) pr l (R j) k -
        2 * charge1646 Z.testPrice (r j) pr l (ident1615 E C) (fun _ => s) - 2 * (w - V)) := by
  intro Y ends zero seg W w V price η Δ gain cost
  have hN : 0 < normalizer t :=
    mul_pos (mul_pos (Nat.cast_pos.mpr t.many) (batch_pos G)) t.out.mass_pos
  have avg := averagedList1651 Z Y owner Q δ zero seg
  let F := fun j => charge1646 Z.testPrice (r j) pr l (M j) h +
    charge1646 Z.testPrice (r j) pr l (R j) k -
    2 * charge1646 Z.testPrice (r j) pr l (ident1615 E C) (fun _ => s)
  let D := fun j => (Y ⊔ (Finset.univ.filter (fun i => owner i = j)).sup
    (fun i => Q i (δ i))).cost - Y.cost
  let E₀ := Asymptotic.const Z.U ε
  refine sweep1660 _ w V (price+ε) η hN F Δ (fun j => D j - E₀) (((Y ⊔ W).cost - Y.cost) - E₀)
    ?_ ?_ ?_ cost
  · intro j
    have h₁ := endpoints1659 (r j) pr l Z (M j) h (R j) k s (D j - E₀) (by
      rw [← add_sub_assoc,sub_le_iff_le_add]
      exact ends j)
    rw [hn j] at h₁
    exact h₁
  · have hn' : (Fintype.card J:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub,inv_smul_smul₀ hn']
    exact sub_le_sub avg le_rfl
  · rw [← sub_sub,map_sub]
    exact sub_le_sub gain le_rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.charged1713
