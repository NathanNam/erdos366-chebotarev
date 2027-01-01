import SK1623Scale
import SK1623Range
import SK1622End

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


open Erdos366.QuotientTerm
open Global366.GainLink.Packet
open scoped BigOperators
omit [IsGalois ℚ E]
set_option maxHeartbeats 2000000
set_option maxRecDepth 17000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L)

theorem shift1623 (hp : splitSequence E pr p₀) (hc : 0 < cap)
    {I : Type} [Fintype I] [Nonempty I] (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G)
      (t : List (Move1493Wide d G cap)) (j : Fin (G^2)),
      let p := (schedule1530 d sys p₀ pr cap Z C shape current r t j).p
      ∀ (i : I → Alphabet d) (l : ℕ), l ≤ 2*G^40 →
      (∀ α c b z (φ : E →+* ℂ),
        ‖φ ((p.pkt α (i c)).value b z)‖ ≤ Real.exp (baseWidth1514 d pr p₀ G + (G:ℝ)^4)) →
      (∀ b ∈ Set.Icc 0 (2*(G:ℝ)^6), ∀ α c, |pieceNet228 d p sys pr l b α (i c) -
        b * chargeWidth228 d p pr l (reserveDepth d p₀ G) α (i c)| ≤ (G:ℝ)^5) →
      ∀ x θ : ℝ, |x| ≤ T → 0 ≤ θ → θ ≤ T →
        let u := restrictTo d p i
        |increment (shiftObs187 u x) sys pr l (1 : Matrix I I (𝓞 E)) (fun _ => θ) -
          θ * shiftSlope187 u pr l (reserves245 d i).card (reserveDepth d p₀ G)| ≤ ε := by
  have : Nonempty (Alphabet d) := ⟨reserveCol187 d⟩
  filter_upwards [scales1623 d p₀ pr hp,large265 hc T,
    limit265 cap (Fintype.card I) (Module.finrank ℚ E) (Fintype.card (Alphabet d)) T he]
    with G bounds large limit
  intro r t j p i l hl hv hpacket x θ hx hθ hθ' u
  let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
  obtain ⟨hU,hD,hD',hpr⟩ := bounds
  obtain ⟨hg,hb,htop⟩ := large
  have hi : Fintype.card (Fin (G-1)) ≤ G := by rw [Fintype.card_fin]; omega
  have hm : ∀ a b, p.mix a b = ∏ k, grid1498Wide d t k (q.word a k) (q.word b k) :=
    grid1585 d sys p₀ pr cap Z C shape current r t j
  have floor (z : Fin u.A) : u.floor z ≤ (G:ℝ)^6 + cap*(G:ℝ) :=
    sub_le_iff_le_add'.mp (abs_le.mp (rangeFloor1497Wide d p₀ t q hc z)).2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := range265 u hc hi (levels1497Wide d t)
    (levelsRange1497Wide d t hc) q.word q.top hg hb
  obtain ⟨h₅,h₆⟩ := top1623 u hc hg hb floor
  have ht' : |x+θ| ≤ (G:ℝ)^6/4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hθ]
    linarith only [hx,hθ',htop]
  exact (tensor265 d p i sys pr l sys.v₀ (reserveDepth d p₀ G) (by omega) hc hi
    (levels1497Wide d t) (levelsRange1497Wide d t hc) q.word q.top (grid1498Wide d t)
    hm (entries1623 d t) (zone1497 d) (baseWidth1514 d pr p₀ G) hU hD hD' q.width
    (hpr l hl) hv h₁ h₂ (fun x' hx' => hpacket _ ⟨(h₃ x' hx').1, h₅ x' hx'⟩)
    (hpacket _ ⟨h₄.1,h₆⟩) x θ (by linarith only [hx,htop,abs_nonneg x]) ht' hθ).trans
      (limit θ hθ hθ')
theorem live1623 (hp : splitSequence E pr p₀) (hc : 0 < cap) (K : ℝ)
    {I : Type} [Fintype I] [Nonempty I] (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G),
      sharpRun1552 d sys p₀ pr cap Z C shape current K r →
      ∀ t : List (Move1493Wide d G cap), t.length < G → ∀ j : Fin (G^2),
      let p := (schedule1530 d sys p₀ pr cap Z C shape current r t j).p
      ∀ (i : I → Alphabet d) (l : ℕ), l ≤ 2*G^40 →
      (∀ b ∈ Set.Icc 0 (2*(G:ℝ)^6), ∀ α c, |pieceNet228 d p sys pr l b α (i c) -
        b * chargeWidth228 d p pr l (reserveDepth d p₀ G) α (i c)| ≤ (G:ℝ)^5) →
      ∀ x θ : ℝ, |x| ≤ T → 0 ≤ θ → θ ≤ T →
        let u := restrictTo d p i
        |increment (shiftObs187 u x) sys pr l (1 : Matrix I I (𝓞 E)) (fun _ => θ) -
          θ * shiftSlope187 u pr l (reserves245 d i).card (reserveDepth d p₀ G)| ≤ ε := by
  filter_upwards [height1622 d sys p₀ pr cap Z C shape current hp K,
      shift1623 d sys p₀ pr cap Z C shape current hp hc (I:=I) T he]
    with G height shift r hsharp t ht j p i l hl
  exact shift r t j i l hl (fun α c => height r hsharp t ht j α (i c))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shift1623
#print axioms Erdos366.Skeleton.Neutral.live1623
