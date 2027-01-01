import SK245Sweep
import SK245Three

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
open scoped BigOperators
variable {C : Type} [Fintype C] [Nonempty C]
  (p : Plan d G) (j : C → Alphabet d)
  (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)
  (v : FinPlace E) (D₀ : ℝ)
local notation "R₀" => restrictTo d p j
local notation "S₀" => shiftSlope187 R₀ pr l (Finset.card (reserves245 d j)) D₀
local notation "M₀" => (1 : Matrix C C (𝓞 E))
local notation "b₀" => debit228 d p j sys pr l
local notation "ι₀" => cells229 R₀ C
local notation "ord₀" => (ι₀ ≃ Fin (Fintype.card ι₀))
local notation "F₀" => shiftCost187 R₀ sys pr l
set_option maxHeartbeats 9500000

omit [IsGalois ℚ E] in
/-- Two outside upper comparisons and one central lower comparison
give all intermediate slopes. The same ordering works at all three. -/
theorem triplet245 (hG : 0 < G) (o : ord₀) (w : Fin p.A × C → ℝ)
    {H X R e : ℝ} (hf : ∀ a, |p.floor a - X| ≤ H) (hH : 0 ≤ H)
    (hR : 0 ≤ R) (he : 0 ≤ e)
    (hm : (𝔼 i, price245 R₀ w i) = S₀)
    (ho : Antitone (fun k => p.floor (o.symm k).1.1)) :
    let B := (G:ℝ)^6/2
    (∀ u ∈ ({-B,B} : Set ℝ),
      (∀ a c, |pieceNet228 d p sys pr l (X+u-H) a (j c) -
        (X+u-H) * chargeWidth228 d p pr l D₀ a (j c)| ≤ e) ∧
      step229 R₀ M₀ pr l v o (fun _ => X+u-H) (depth245 R₀ u) w R e) →
    (∀ a c, |pieceNet228 d p sys pr l (X+H) a (j c) -
      (X+H) * chargeWidth228 d p pr l D₀ a (j c)| ≤ e) →
    step229 R₀ M₀ pr l v o (depth245 R₀ 0) (fun _ => X+H) w R e →
    ∀ t θ : ℝ, |t| ≤ (G:ℝ)^6/4 → |t+θ| ≤ (G:ℝ)^6/4 → 0 ≤ θ →
    |increment (shiftObs187 R₀ t) sys pr l M₀ (fun _ => θ) - θ * S₀| ≤
      8*θ*(3*(Fintype.card C * (2*H*R+2*e)))/(G:ℝ)^6 := by
  intro B outer center step t θ ht htθ hθ
  let c := b₀ + linear203 (price245 R₀ w) 0 (depth245 R₀ 0)
  let A := (Fintype.card C:ℝ) * (2*H*R+2*e)
  have hA : 0 ≤ A := by unfold A; positivity
  have up : ∀ u ∈ ({-B,B} : Set ℝ), F₀ u - (c + u*S₀) ≤ A := by
    intro u hu
    obtain ⟨hc,hs⟩ := outer u hu
    exact upper245 d p j sys pr l v D₀ o w hf hR hm u
      (fun _ _ h => add_le_add_left (ho h) _) hc hs
  have low : c - F₀ 0 ≤ A := lower245 d p j sys pr l v D₀ o w hf hR hm center step
  have hB : 0 < B := by unfold B; positivity
  have all := three245 (shiftConvex187 R₀ sys pr l) hB hA
    (up _ (Set.mem_insert _ _)) (up _ (by simp)) low
  exact shiftTapBound187 R₀ sys pr l (Finset.card (reserves245 d j)) D₀ hG all ht htθ hθ

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.triplet245
