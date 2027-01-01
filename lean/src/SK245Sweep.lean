import SK245Short
import SK245Width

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
theorem upper245 (o : ord₀) (w : Fin p.A × C → ℝ)
    {H X R e : ℝ} (hf : ∀ a, |p.floor a - X| ≤ H) (hR : 0 ≤ R)
    (hm : (𝔼 i, price245 R₀ w i) = S₀) (u : ℝ)
    (ha : Antitone (fun k => depth245 R₀ u (o.symm k).1))
    (hc : ∀ a c, |pieceNet228 d p sys pr l (X+u-H) a (j c) -
      (X+u-H) * chargeWidth228 d p pr l D₀ a (j c)| ≤ e)
    (hs : step229 R₀ M₀ pr l v o (fun _ => X+u-H) (depth245 R₀ u) w R e) :
    F₀ u - (b₀ + linear203 (price245 R₀ w) 0 (depth245 R₀ 0) + u*S₀) ≤
      Fintype.card C * (2*H*R + 2*e) := by
  obtain ⟨h1,h2,_,_⟩ := nearby245 R₀ H X hf u
  have h := shortStep245 R₀ sys pr l v (pure229 d p j pr l) o
    (fun _ => X+u-H) (depth245 R₀ u) w hR e b₀ h1 h2 ha hs
  dsimp only at h
  erw [real245 R₀ sys pr l b₀ u,affine245 R₀ w u,constant245 R₀ w (X+u-H),hm] at h
  have h' := (abs_le.mp (uniform245 d p j sys pr l D₀ _ e hc)).2
  linarith only [h,h']

omit [IsGalois ℚ E] in
theorem lower245 (o : ord₀) (w : Fin p.A × C → ℝ)
    {H X R e : ℝ} (hf : ∀ a, |p.floor a - X| ≤ H) (hR : 0 ≤ R)
    (hm : (𝔼 i, price245 R₀ w i) = S₀)
    (hc : ∀ a c, |pieceNet228 d p sys pr l (X+H) a (j c) -
      (X+H) * chargeWidth228 d p pr l D₀ a (j c)| ≤ e)
    (hs : step229 R₀ M₀ pr l v o (depth245 R₀ 0) (fun _ => X+H) w R e) :
    b₀ + linear203 (price245 R₀ w) 0 (depth245 R₀ 0) - F₀ 0 ≤
      Fintype.card C * (2*H*R + 2*e) := by
  obtain ⟨_,_,h1,h2⟩ := nearby245 R₀ H X hf 0
  rw [add_zero X] at h1 h2
  have h := shortStep245 R₀ sys pr l v (pure229 d p j pr l) o
    (depth245 R₀ 0) (fun _ => X+H) w hR e b₀ h1 h2 (fun _ _ _ => le_rfl) hs
  dsimp only at h
  erw [real245 R₀ sys pr l b₀ 0,constant245 R₀ w (X+H),hm] at h
  have h' := (abs_le.mp (uniform245 d p j sys pr l D₀ _ e hc)).1
  linarith only [h,h']

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.upper245
#print axioms Erdos366.Skeleton.Neutral.lower245
