import SK265Tensor
import SK265Large
import SK265Limit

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
set_option maxHeartbeats 9200000

omit [IsGalois ℚ E] in
/-- Uniform in the packet, prefix, retained list and tensor factors.
The three single-packet endpoint errors are allowed to be as large as G^5.
The threshold depends on the fixed field degree, alphabet sizes, H, T and ε. -/
theorem uniform265 {C J : Type} [Fintype C] [Nonempty C] [Fintype J] [Nonempty J]
    {H : ℝ} (hH : 0 < H) (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ G : ℕ in atTop, ∀ (p : Plan d G) (j : C → Alphabet d)
    (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)
    (_v : FinPlace E) (D₀ : ℝ) (I : Type) [Fintype I]
    (_hi : Fintype.card I ≤ G)
    (a : I → J → ℝ) (_ha : ∀ i j, 0 ≤ a i j ∧ a i j ≤ H)
    (word : Fin p.A ≃ (I → J))
    (_hd : ∀ z, p.floor z = (G:ℝ)^6 + ∑ i, a i (word z i))
    (F : I → Matrix J J (𝓞 E))
    (_hm : ∀ α β, p.mix α β = ∏ i, F i (word α i) (word β i))
    (_hf : ∀ i α β (φ : E →+* ℂ), ‖φ (F i α β)‖ ≤ Real.exp ((G:ℝ)^4))
    (Z : Finset J) (U : ℝ) (_hU : U ≤ 2*(G:ℝ)^100)
    (_hD : 0 ≤ D₀) (_hD' : D₀ ≤ (G:ℝ)^4)
    (_hw : ∀ α, p.width α = U + ∑ i, if word α i ∈ Z then -D₀ else 0)
    (_hp : Real.log (modulus pr l) + D₀ ≤ U-(G:ℝ)^5)
    (_hv : ∀ α c b z (φ : E →+* ℂ),
      ‖φ ((p.pkt α (j c)).value b z)‖ ≤ Real.exp (U+(G:ℝ)^4)),
    (∀ b ∈ Set.Icc 0 ((G:ℝ)^250), ∀ α c, |pieceNet228 d p sys pr l b α (j c) -
      b * chargeWidth228 d p pr l D₀ α (j c)| ≤ (G:ℝ)^5) →
    ∀ t θ : ℝ, |t| ≤ T → 0 ≤ θ → θ ≤ T →
      let r := restrictTo d p j
      |increment (shiftObs187 r t) sys pr l (1 : Matrix C C (𝓞 E)) (fun _ => θ) -
        θ * shiftSlope187 r pr l (reserves245 d j).card D₀| ≤ ε := by
  filter_upwards [large265 hH T,limit265 H (Fintype.card C) (Module.finrank ℚ E)
    (Fintype.card J) T he] with G hs hc
  intro p j sys pr l v D₀ I fI hi a ha word hd F hm hf Z U hU hD hD' hw hp hv
    hpacket t θ ht hθ hθ'
  obtain ⟨hg,hb,htop⟩ := hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := range265 (restrictTo d p j) hH hi a ha word hd hg hb
  have ht' : |t+θ| ≤ (G:ℝ)^6/4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hθ]
    linarith only [ht,hθ',htop]
  exact (tensor265 d p j sys pr l v D₀ (by omega) hH hi a ha word hd F hm hf Z U
    hU hD hD' hw hp hv h₁ h₂ (fun u hu => hpacket _ (h₃ u hu))
    (hpacket _ h₄) t θ (by linarith only [ht,htop,abs_nonneg t]) ht' hθ).trans (hc θ hθ hθ')

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.uniform265
