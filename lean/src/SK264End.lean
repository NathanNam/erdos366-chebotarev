import SK264Mix
import SK264Bound
import SK264Ceiling
import SK263End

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

omit [IsGalois ℚ E]
local notation "k₀" => (Fintype.card C : ℝ)
local notation "N₀" => (Module.finrank ℚ E : ℝ)

include v in
/-- A finite error estimate in terms of the unmixed packet heights
and sums of absolute coefficients in the priming matrix. -/
theorem packet264 {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (hG : 0 < G) (hi : Fintype.card I ≤ G) {H : ℝ} (hH : 0 < H)
    (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j ∧ a i j ≤ H)
    (word : Fin p.A ≃ (I → J)) (D : ℝ)
    (hd : ∀ z, p.floor z = D + ∑ i, a i (word z i))
    {V U M e : ℝ} (hD : 0 ≤ D₀) (hM : 0 ≤ M) (he : 0 ≤ e)
    (hlo : ∀ a, V ≤ p.width a) (hhi : ∀ a, p.width a ≤ U)
    (hp : Real.log (modulus pr l) + D₀ ≤ V)
    (hv : ∀ α c b z (φ : E →+* ℂ), ‖φ ((p.pkt α (j c)).value b z)‖ ≤ Real.exp U)
    (hmix : ∀ α (φ : E →+* ℂ), (∑ β, ‖φ (p.mix α β)‖) ≤ Real.exp M) :
    let W := k₀ * N₀ * U
    let R := N₀ * (U-V+D₀+M+7)
    let B := (G:ℝ)^6/2
    let μ := fun u => 𝔼 i, depth245 R₀ u i
    let b := radius203 G H
    let q := fun x => ∀ α c, |pieceNet228 d p sys pr l x α (j c) -
      x * chargeWidth228 d p pr l D₀ α (j c)| ≤ e
    (∀ α, p.floor α + B ≤ (G:ℝ)^250) →
    μ 0 + b ≤ (G:ℝ)^250 →
    (∀ u ∈ ({-B,B} : Set ℝ), q (μ u-b)) →
    q (μ 0+b) →
    ∀ t θ : ℝ, |t| ≤ (G:ℝ)^6/4 → |t+θ| ≤ (G:ℝ)^6/4 → 0 ≤ θ →
    |increment (shiftObs187 R₀ t) sys pr l M₀ (fun _ => θ) - θ * S₀| ≤
      8*θ*(3*budget203 G H W (k₀*R) (k₀*e))/(G:ℝ)^6 := by
  intro W R
  have hVU := (hlo ⟨0,p.many⟩).trans (hhi _)
  have hlog : 0 ≤ Real.log (modulus pr l) := Real.log_nonneg
    (by exact_mod_cast Nat.succ_le_of_lt (modulusPositive pr l))
  have hU := (add_nonneg hlog hD).trans (hp.trans hVU)
  have hW : 0 ≤ W := by unfold W; positivity
  have hR : 0 ≤ R := mul_nonneg (Nat.cast_nonneg _) (by linarith only [hVU,hD,hM])
  obtain ⟨hw,hw'⟩ := uniform264 d p j S₀
  have hceil := ceiling264 d p j pr l D₀ hD hhi
  refine shift263 d p j sys pr l v D₀ hG hi hH a ha word D hd
    (fun _ => S₀/k₀) hW hR he (fun i => (hw' i).le.trans hceil) hw
    (fun _ _ => U+M) (mix264 d p j U M hv hmix) ?_
  exact fun _ => bound264 d p j pr l D₀ V U M hD hVU hM hlo hp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.packet264
