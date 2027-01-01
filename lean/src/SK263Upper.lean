import SK263Clip
import SK262End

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

local notation "k₀" => (Fintype.card C : ℝ)
local notation "f₀" => value228 R₀ sys pr l M₀ b₀
omit [IsGalois ℚ E]

theorem upper263 (o : ord₀)
    (w : Fin p.A × C → ℝ) (u : ℝ) {H W R e : ℝ}
    (hW : 0 ≤ W) (hR : 0 ≤ R) (hw : ∀ i, price245 R₀ w i ≤ W)
    (hm : (𝔼 i, price245 R₀ w i) = S₀)
    (ha : Antitone (fun k => depth245 R₀ u (o.symm k).1)) :
    let z := depth245 R₀ u
    let μ := 𝔼 i, z i
    let b := μ-radius203 G H
    let lo : Fin p.A × C → ℝ := fun _ => b
    (𝔼 i, max (b-z i) 0) ≤ error203 G H →
    (∀ a c, |pieceNet228 d p sys pr l b a (j c) -
      b * chargeWidth228 d p pr l D₀ a (j c)| ≤ e) →
    step229 R₀ M₀ pr l v o lo (z ⊔ lo) w R e →
    F₀ u - (b₀ + linear203 (price245 R₀ w) 0 (depth245 R₀ 0) + u*S₀) ≤
      budget203 G H W (k₀*R) (k₀*e) := by
  intro z μ b lo ht hb hs
  have : Nonempty (Fin (restrictTo d p j).A) := ⟨⟨0,p.many⟩⟩
  have hu := uniform245 d p j sys pr l D₀ b e hb
  have hstep := raise229 R₀ M₀ pr l sys v (pure229 d p j pr l) o lo (z ⊔ lo) w R e b₀
    le_sup_right (fun _ _ h => sup_le_sup (ha h) le_rfl) hs
  have hc : f₀ lo - linear203 (price245 R₀ w) 0 lo ≤ k₀*e := by
    unfold lo
    erw [constant245 R₀ w b,hm]
    exact (abs_le.mp hu).2
  have h := top263 f₀ (price245 R₀ w) 0 z (B:=radius203 G H)
    hW (mul_nonneg (Nat.cast_nonneg _) hR) hw (monotone228 R₀ sys pr l M₀ b₀)
    ht hc hstep
  unfold z at h
  erw [real245 R₀ sys pr l b₀ u,affine245 R₀ w u,hm] at h
  unfold budget203
  linarith only [h]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.upper263
