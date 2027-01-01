import SK203Edge
import SK203Mono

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


open scoped BigOperators
open Finset
variable {I J C : Type} [Fintype I] [Fintype J] [Nonempty J] [Fintype C]
  (r : Readings E C G) (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)

theorem affine203 {Z : Type} [Fintype Z] (d w : Z → ℝ) (c u : ℝ) :
    linear203 w c (fun z => d z + u) =
      linear203 w c d + u * (𝔼 z, w z) := by
  unfold linear203
  simp only [add_mul,Finset.expect_add_distrib,Finset.mul_expect,add_assoc]

omit [IsGalois ℚ E] in
/-- A common shift changes only the additive constant of the word
decomposition. The intercept after subtracting the affine prediction
is independent of the shift, as required by the earlier secant lemma. -/
theorem envelope203 (hg : 0 < G) (hi : Fintype.card I ≤ G) {H : ℝ} (hH : 0 < H)
    (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j ∧ a i j ≤ H)
    (word : Fin r.A ≃ (I → J)) (D : ℝ)
    (hd : ∀ z, r.floor z = D + ∑ i, a i (word z i))
    (w : Fin r.A → ℝ) (c : ℝ) {W R e : ℝ} (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hw : ∀ i, w i ≤ W) (u : ℝ)
    (hs : edges203 G H R e (fun z => r.floor z + u) (floorCost203 r sys pr l) w c) :
    |shiftCost187 r sys pr l u - (linear203 w c r.floor + u * (𝔼 z, w z))| ≤
      budget203 G H W R e := by
  let : Nonempty (Fin r.A) := ⟨⟨0,r.many⟩⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs
  rw [← translate203,← affine203]
  refine sweep203 hg hi hH a ha word _ (D+u) ?_ _ w c hW hR hw
    (mono203 r sys pr l) h₁ h₂ h₃ h₄
  intro z
  rw [hd,add_right_comm]

omit [IsGalois ℚ E] in
theorem shift203 (mZ : ℕ) (D₀ : ℝ)
    (hg : 0 < G) (hi : Fintype.card I ≤ G) {H : ℝ} (hH : 0 < H)
    (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j ∧ a i j ≤ H)
    (word : Fin r.A ≃ (I → J)) (D : ℝ)
    (hd : ∀ z, r.floor z = D + ∑ i, a i (word z i))
    (w : Fin r.A → ℝ) (c : ℝ) {W R e : ℝ} (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hw : ∀ i, w i ≤ W)
    (hm : (𝔼 z, w z) = shiftSlope187 r pr l mZ D₀)
    (hs : ∀ u : ℝ, |u| ≤ (G:ℝ)^6/2 →
      edges203 G H R e (fun z => r.floor z + u) (floorCost203 r sys pr l) w c)
    {t θ : ℝ} (ht : |t| ≤ (G:ℝ)^6/4) (htθ : |t+θ| ≤ (G:ℝ)^6/4) (hθ : 0 ≤ θ) :
    |increment (shiftObs187 r t) sys pr l (1 : Matrix C C (𝓞 E)) (fun _ => θ) -
      θ * shiftSlope187 r pr l mZ D₀| ≤ 8*θ*budget203 G H W R e/(G:ℝ)^6 := by
  refine shiftTapBound187 r sys pr l mZ D₀ hg (c := linear203 w c r.floor) ?_ ht htθ hθ
  intro u hu
  rw [← hm]
  exact envelope203 r sys pr l hg hi hH a ha word D hd w c hW hR hw u (hs u hu)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.affine203
#print axioms Erdos366.Skeleton.Neutral.envelope203
#print axioms Erdos366.Skeleton.Neutral.shift203
