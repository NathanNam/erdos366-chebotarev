import SK1493Transition
import SK1493Edge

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


open scoped BigOperators
open Global366.GainLink.Packet
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) {v : FinPlace E} (lab : ScaledModel v 0) (C : ℝ) (D m s k : ℕ)
    (Q : Offers1493 d pr cap G)

open Asymptotics
def ends1493 (H W R e : ℝ) : Prop :=
  (∀ j, endData1493 d sys p₀ pr (Q [] j) (reserveRows187 d) 0 H W R e) ∧
    ∀ (i : Move1493 d G cap) t, (i::t).length = G →
      endData1493 d sys p₀ pr (Q t i.j) i.M i.h H W R e

omit [IsGalois ℚ E] in
theorem vanishes1493 : Tendsto (error1493 d) atTop (𝓝 0) := by
  have ht : Tendsto (fun G : ℕ => (2:ℝ) * G) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  change Tendsto (fun G : ℕ => (Count d:ℝ)*(9/(2*(G:ℝ)))) atTop (𝓝 0)
  simpa only [mul_zero] using (tendsto_const_nhds
    (x := (Count d : ℝ))).mul (tendsto_const_nhds (x := (9:ℝ)) |>.div_atTop ht)

omit [IsGalois ℚ E] in
theorem chainProof1493 (repr : Erdos366.PacketCosts.Represents sys lab) (hc : 0 < C)
    (T : ∀ G, Offers1493 d pr cap G) {H : ℝ} (hH : 0 < H)
    {W R e : ℕ → ℝ} (hg : ∀ᶠ G in atTop, 0 ≤ W G ∧ 0 ≤ R G)
    (hd : ∀ᶠ G in atTop, ends1493 d sys p₀ pr cap (T G) H (W G) (R G) (e G))
    (hf : ∀ᶠ G in atTop, fit1493 d sys p₀ pr cap lab C D m s k (T G)) :
    ∀ᶠ G in atTop,
      let B := budget203 G H (W G) (R G) (e G)
      chain1493 d sys p₀ pr cap (T G) (-B) B (error1493 d G) := by
  filter_upwards [hg,hd,hf,transition1493 d sys p₀ pr cap lab C D m s k repr hc,
    eventually_gt_atTop 0] with G hn h f ht hp
  constructor
  · rintro (_|⟨i,t⟩) hh
    · simp only [List.length_nil] at hh
      omega
    exact (abs_le.mp (endpoint1493 d sys p₀ pr _ _ _ hp hH hn.1 hn.2 (h.2 i t hh))).2
  · rintro (_|⟨i,t⟩) hh j
    · exact le_add_of_le_of_nonneg
        (abs_le.mp (endpoint1493 d sys p₀ pr _ _ _ hp hH hn.1 hn.2 (h.1 j))).1
        (by unfold error1493; positivity)
    exact ht (T G) f i t hh j


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ends1493
#print axioms Erdos366.Skeleton.Neutral.vanishes1493
#print axioms Erdos366.Skeleton.Neutral.chainProof1493
