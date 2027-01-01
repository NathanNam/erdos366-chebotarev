import SK1757End
import SK1623End
import SK1630End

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
set_option maxHeartbeats 2600000
set_option maxRecDepth 17000

theorem depths1758 (cap : ℝ) (hc : 0 < cap) :
    ∀ᶠ G : ℕ in atTop, 0 < G ∧
      (G:ℝ)^6 - cap * G ∈ Set.Icc 0 ((G:ℝ)^250) ∧
      (G:ℝ)^6 + cap * G ∈ Set.Icc 0 ((G:ℝ)^250) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop cap),
    eventually_ge_atTop 2] with G hcap hg
  have hg' : (2:ℝ) ≤ G := by exact_mod_cast hg
  have h : (1:ℝ) ≤ G := one_le_two.trans hg'
  have h₁ : cap*G ≤ (G:ℝ)^6 := calc
    _ ≤ (G:ℝ)*G := mul_le_mul_of_nonneg_right hcap (Nat.cast_nonneg G)
    _ = (G:ℝ)^2 := (sq _).symm
    _ ≤ _ := pow_le_pow_right₀ h (by decide)
  have h₂ : 2*(G:ℝ)^6 ≤ (G:ℝ)^250 := calc
    _ ≤ (G:ℝ)*G^6 := mul_le_mul_of_nonneg_right hg' (by positivity)
    _ = (G:ℝ)^7 := (pow_succ' _ 6).symm
    _ ≤ _ := pow_le_pow_right₀ h (by decide)
  have h₃ : 0 ≤ cap*G := by positivity
  exact ⟨by omega,⟨sub_nonneg.mpr h₁,by linarith only [h₁,h₂,h₃]⟩,
    ⟨by positivity, by linarith only [h₁,h₂]⟩⟩

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L)

theorem point1758 (hp : splitSequence E pr p₀) (rep : Erdos366.PacketCosts.Represents sys Z)
    (hC : 1 ≤ C) (hc : 0 < cap) (K : ℝ) {I : Type} [Fintype I] [Nonempty I] :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G),
      sharpRun1552 d sys p₀ pr cap Z C shape current K r →
      ∀ t : List (Move1493Wide d G cap), t.length < G → ∀ j : Fin (G^2),
      let p := (schedule1530 d sys p₀ pr cap Z C shape current r t j).p
      ∀ (i : I → Alphabet d) (l : ℕ), l ≤ 2*G^40 →
      |discrepancy230 d p i pr sys.C (center1757 d p i pr (reserveDepth d p₀ G)) l| ≤
        (Fintype.card I:ℝ) * (2*(cap*G)*((Module.finrank ℚ E:ℝ) *
          (((Fintype.card (Alphabet d):ℝ)+11)*(G:ℝ)^5)) + 12) := by
  filter_upwards [depths1758 cap hc,scales1623 d p₀ pr hp,
    height1622 d sys p₀ pr cap Z C shape current hp K,
    packetError1630 d sys p₀ pr cap Z C shape current hp rep hC]
    with G hdepth bounds height packet r hsharp t ht j p i l hl
  obtain ⟨hg,hlo,hhi⟩ := hdepth
  obtain ⟨hU,hD,hD',hpr⟩ := bounds
  let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
  let W := baseWidth1514 d pr p₀ G
  let J := (Fintype.card (Alphabet d):ℝ)
  let U := W + (G:ℝ)^4
  let V := W - (G:ℝ)^5
  let D := reserveDepth d p₀ G
  let B := (J+1)*(G:ℝ)^5
  let e := (Module.finrank ℚ E:ℝ)
  have hi : Fintype.card (Fin (G-1)) ≤ G := by rw [Fintype.card_fin];omega
  have hm : ∀ a b, p.mix a b = ∏ k, grid1498Wide d t k (q.word a k) (q.word b k) :=
    grid1585 d sys p₀ pr cap Z C shape current r t j
  have lo : ∀ a, V ≤ p.width a := by
    intro a
    change _ ≤ q.p.width a
    rw [q.width]
    exact (width265 (W:=W) hi hD hD' (fun k => q.word a k ∈ zone1497 d)).1
  have hVU : V ≤ U := (sub_le_self W (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have bound := bound264 d p i pr l D V U B hD hVU (by unfold B J; positivity) lo (hpr l hl)
  have rate := bound.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (scale265 (J:=J) (by exact_mod_cast hg) hD' hU).2 (Nat.cast_nonneg _)) _)
  have mix := rows265 G hg hi q.word p.mix (grid1498Wide d t) hm (entries1623 d t)
  have atDepth := packet r t ht j l hl
  have high := height r hsharp t ht j
  have h := sweep1757 d p i sys pr l D (U:=U) (M:=B)
    (R:=e*((J+11)*(G:ℝ)^5)) (e:=6)
    (rangeFloor1497Wide d p₀ t q hc) (by unfold e J; positivity) (by norm_num) hhi.2
    (fun a c => high a (i c)) mix rate
    (fun a c => atDepth _ hlo a (i c)) (fun a c => atDepth _ hhi a (i c))
  rw [show (2:ℝ)*6 = 12 by norm_num] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.depths1758
#print axioms Erdos366.Skeleton.Neutral.point1758
