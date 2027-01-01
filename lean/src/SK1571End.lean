import SK1571Factors
import SK1571Room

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


open Global366.GainLink.Packet
open scoped BigOperators NumberField
open Real Module
set_option maxHeartbeats 5200000
set_option maxRecDepth 18500

omit [IsGalois ℚ E]

theorem depthLower1571 (pr : Finset Nat.Primes) (p₀ : ℕ → ℕ)
    (hp : splitSequence E pr p₀)
    (scale : Tendsto (fun G => baseWidth1514 d pr p₀ G / (G:ℝ)^100) atTop (𝓝 1)) :
    ∀ᶠ G : ℕ in atTop, ∀ {cap W : ℝ} (t : List (Move1493Wide d G cap))
      (q : Array1497Wide d p₀ t W) (i : Move1493Wide d G cap), t.length = G-1 →
      ∀ p : ℕ, Real.log p ≤ (G:ℝ)^6 + 1 + Erdos366.UniformStep.grain G →
      ∀ l : ℕ, l ≤ G^40 → ∀ F : ℝ, baseWidth1514 d pr p₀ G ≤ F →
      ∀ σ z, 0 ≤ depth1557 d p₀ t q i z F σ - Real.log (modulus pr l) ∧
        ModO.repConstant (RingOfIntegers.basis E) * (p:ℝ)^(max 1 (Fintype.card L)) ≤
          Real.exp (depth1557 d p₀ t q i z F σ - Real.log (modulus pr l)) := by
  let C := ModO.repConstant (RingOfIntegers.basis E)
  let k := max 1 (Fintype.card L)
  have grow : Tendsto (fun G : ℕ => (G:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [terminalDepth1571 d pr p₀ hp, grow.eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_ge_atTop
      (2*(loss1571 d + log (modulus pr 1) + C + 3*(k:ℝ)))),
    scale.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))]
    with G hlower hg hK hb cap W t q i ht p hprime l hl F hF σ z
  have hg₀ : 0 < (G:ℝ) := zero_lt_one.trans_le hg
  have home : (G:ℝ)^100 / 2 ≤ baseWidth1514 d pr p₀ G := by
    have hle : (1:ℝ)/2 * (G:ℝ)^100 < baseWidth1514 d pr p₀ G :=
      (lt_div_iff₀ (pow_pos hg₀ 100)).mp hb
    linarith only [hle]
  exact room1571 (G:=G) pr (loss1571 d) C k (by unfold loss1571; positivity)
    (ModO.repConstant_nonneg _) hg hK p l hprime hl _
    ((sub_le_sub (home.trans hF) le_rfl).trans (hlower t q i ht F σ z))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.depthLower1571
