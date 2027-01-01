import SK265Rows
import SK265Scale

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
theorem tensor265 {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (hG : 0 < G) {H : ℝ} (hH : 0 < H)
    (hi : Fintype.card I ≤ G)
    (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j ∧ a i j ≤ H)
    (word : Fin p.A ≃ (I → J))
    (hd : ∀ z, p.floor z = (G:ℝ)^6 + ∑ i, a i (word z i))
    (F : I → Matrix J J (𝓞 E))
    (hm : ∀ α β, p.mix α β = ∏ i, F i (word α i) (word β i))
    (hf : ∀ i α β (φ : E →+* ℂ), ‖φ (F i α β)‖ ≤ Real.exp ((G:ℝ)^4))
    (Z : Finset J) (U : ℝ) (hU : U ≤ 2*(G:ℝ)^100)
    (hD : 0 ≤ D₀) (hD' : D₀ ≤ (G:ℝ)^4)
    (hw : ∀ α, p.width α = U + ∑ i, if word α i ∈ Z then -D₀ else 0)
    (hp : Real.log (modulus pr l) + D₀ ≤ U-(G:ℝ)^5)
    (hv : ∀ α c b z (φ : E →+* ℂ),
      ‖φ ((p.pkt α (j c)).value b z)‖ ≤ Real.exp (U+(G:ℝ)^4))
    (htop : ∀ α, p.floor α + (G:ℝ)^6/2 ≤ (G:ℝ)^250)
    (hmid : (𝔼 i, depth245 R₀ 0 i) + radius203 G H ≤ (G:ℝ)^250)
    (hlow : ∀ u ∈ ({-((G:ℝ)^6/2),(G:ℝ)^6/2} : Set ℝ),
      let b := (𝔼 i, depth245 R₀ u i) - radius203 G H
      ∀ α c, |pieceNet228 d p sys pr l b α (j c) -
        b * chargeWidth228 d p pr l D₀ α (j c)| ≤ (G:ℝ)^5)
    (hhigh : let b := (𝔼 i, depth245 R₀ 0 i) + radius203 G H
      ∀ α c, |pieceNet228 d p sys pr l b α (j c) -
        b * chargeWidth228 d p pr l D₀ α (j c)| ≤ (G:ℝ)^5)
    (t θ : ℝ) (ht : |t| ≤ (G:ℝ)^6/4) (htθ : |t+θ| ≤ (G:ℝ)^6/4) (hθ : 0 ≤ θ) :
    |increment (shiftObs187 R₀ t) sys pr l M₀ (fun _ => θ) - θ * S₀| ≤
      8*θ*(3*budget203 G H (k₀*N₀*(3*(G:ℝ)^100))
        (k₀*(N₀*(((Fintype.card J:ℝ)+11)*(G:ℝ)^5))) (k₀*(G:ℝ)^5))/(G:ℝ)^6 := by
  have hn : 1 ≤ (G:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hG
  have hr := rows265 G hG hi word p.mix F hm hf
  have hpair (α : Fin p.A) : U-(G:ℝ)^5 ≤ p.width α ∧ p.width α ≤ U+(G:ℝ)^4 := by
    rw [hw]
    exact width265 hi hD hD' (fun i => word α i ∈ Z)
  have h := packet264 d p j sys pr l v D₀ hG hi hH a ha word ((G:ℝ)^6) hd
    (M:=((Fintype.card J:ℝ)+1)*(G:ℝ)^5) (e:=(G:ℝ)^5) hD (by positivity) (by positivity)
    (fun α => (hpair α).1) (fun α => (hpair α).2) hp hv hr
    htop hmid hlow hhigh t θ ht htθ hθ
  refine h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)) (by positivity))
  obtain ⟨hl,hu⟩ := scale265 (J:=(Fintype.card J:ℝ)) hn hD' hU
  exact budget265 hG hH (mul_le_mul_of_nonneg_left hl (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tensor265
