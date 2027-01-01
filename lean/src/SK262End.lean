import SK262Step
import SK262Fit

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

include v in
omit [IsGalois ℚ E] in
/-- Both exterior sweeps and the central sweep from a single table of
literal square means. The only remaining isolated packet tests are
at the three depths used in the envelope argument. -/
theorem triplet262 (hG : 0 < G)
    {H X R e : ℝ} (hf : ∀ a, |p.floor a - X| ≤ H) (hH : 0 ≤ H)
    (hR : 0 ≤ R) (he : 0 ≤ e)
    (W : (Fin p.A × C) → (E →+* ℂ) → ℝ)
    (hc : X + (G:ℝ)^6/2 + H ≤ (G:ℝ)^250)
    (hm : ∀ (i : ι₀) (φ : E →+* ℂ),
      (𝔼 x, ‖φ (signal R₀ i.1.1 i.2 (M₀ i.1.2) x)‖^2) ≤ Real.exp (W i.1 φ)^2)
    (hr : (𝔼 i, rate262 (W i) (modulus pr l)) ≤ S₀/(Fintype.card C:ℝ) + R) :
    let B := (G:ℝ)^6/2
    (∀ u ∈ ({-B,B} : Set ℝ), ∀ a c, |pieceNet228 d p sys pr l (X+u-H) a (j c) -
        (X+u-H) * chargeWidth228 d p pr l D₀ a (j c)| ≤ e) →
    (∀ a c, |pieceNet228 d p sys pr l (X+H) a (j c) -
      (X+H) * chargeWidth228 d p pr l D₀ a (j c)| ≤ e) →
    ∀ t θ : ℝ, |t| ≤ (G:ℝ)^6/4 → |t+θ| ≤ (G:ℝ)^6/4 → 0 ≤ θ →
    |increment (shiftObs187 R₀ t) sys pr l M₀ (fun _ => θ) - θ * S₀| ≤
      8*θ*(3*(Fintype.card C * (2*H*R+2*e)))/(G:ℝ)^6 := by
  intro B outer center
  obtain ⟨w,hw,hw'⟩ := fit262 R₀ (fun i => rate262 (W i) (modulus pr l)) S₀ R hr
  obtain ⟨o,ho⟩ := sort262 (fun i : ι₀ => p.floor i.1.1)
  have hB : 0 ≤ B := by unfold B; positivity
  have hmax : X + B + H ≤ (G:ℝ)^250 := hc
  have step (s t : Fin p.A × C → ℝ) (hst : s ≤ t) (ht : ∀ i, t i ≤ (G:ℝ)^250) :
      step229 R₀ M₀ pr l v o s t w R e :=
    ordered262 R₀ M₀ pr l v o s t w R e (fun i => W i.1) hst ht hm (fun i => hw' i.1) he
  refine triplet245 d p j sys pr l v D₀ hG o w hf hH hR he hw ho ?_ center ?_
  · intro u hu
    refine ⟨outer u hu,?_⟩
    have hu' : u ≤ B := by
      rcases hu with hu|hu
      · exact (show u = -B from hu).le.trans (neg_le_self hB)
      · exact (show u = B from hu).le
    obtain ⟨ha,_,hb,_⟩ := nearby245 R₀ H X hf u
    exact step _ _ ha fun i => (hb i).trans
      ((add_le_add_left (add_le_add_right hu' X) H).trans hmax)
  · obtain ⟨_,_,hb,_⟩ := nearby245 R₀ H X hf 0
    rw [add_zero X] at hb
    exact step _ _ hb fun _ => by linarith only [hB,hmax]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.triplet262
