import SK1514Source
import SK1513End
import Widths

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


open Erdos366.RawPacket
open Module Erdos366.MomentProof Erdos366.RingGate Erdos366.QuotientTerm
open Erdos366.RunFactors Erdos366.CascadeGate Erdos366.TwoCuts Erdos366.BaseChange
open Global366.GainLink.Packet Erdos366.WidthRange
open scoped NumberField
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

variable (pr : Finset Nat.Primes) (p₀ : ℕ → ℕ)

def baseWidth1514 (G : ℕ) :=
  reserved (primes1514 pr) (finrank ℚ E) (denom1514 d) (p₀ G) G 0

def envelope1514 (G : ℕ) : ℝ := 5*(G:ℝ)^100

def entry1514 (G : ℕ) (hb : 0 < batch G) : Prop :=
  ∀ (tag : L → Sector) (I : Sector) (tree : Tree L Unit),
    Ordered I tree → labels tag tree →
    available1513 d (primes1514 pr) p₀ (denom1514 d)
      (Erdos366.LeafScale.digits (finrank ℚ E) (denom1514 d) G)
      (Erdos366.WidthRange.x (denom1514 d) (p₀ G) G) (Erdos366.WidthRange.y (denom1514 d) G)
      hb tag I tree (envelope1514 G) (baseWidth1514 d pr p₀ G)

omit [IsGalois ℚ E] in
theorem upper1514 {G : ℕ} (hg : 0 < G)
    (h : baseWidth1514 d pr p₀ G / (G:ℝ)^100 ≤ 2) :
    baseWidth1514 d pr p₀ G + 3*(Real.log G)^3 ≤ envelope1514 G := by
  have hG : 1 ≤ (G:ℝ) := by exact_mod_cast hg
  have hg' : 0 < (G:ℝ) := by positivity
  have hl := Real.log_nonneg hG
  have h₁ : Real.log G ≤ (G:ℝ) := (Real.log_le_sub_one_of_pos hg').trans (sub_le_self _ zero_le_one)
  have h₂ : (Real.log G)^3 ≤ (G:ℝ)^100 :=
    (pow_le_pow_left₀ hl h₁ 3).trans (pow_le_pow_right₀ hG (by norm_num))
  unfold envelope1514
  linarith only [(div_le_iff₀ (pow_pos hg' 100)).mp h,h₂]

omit [IsGalois ℚ E] in
theorem initial1514 (hs : splitSequence E pr p₀) :
    Tendsto (fun G => baseWidth1514 d pr p₀ G / (G:ℝ)^100) atTop (𝓝 1) ∧
    ∀ᶠ G : ℕ in atTop,
      G ≤ Erdos366.WidthRange.x (denom1514 d) (p₀ G) G ∧
      0 ≤ reserveDepth d p₀ G ∧ 0 ≤ baseWidth1514 d pr p₀ G ∧
      baseWidth1514 d pr p₀ G + 3*(Real.log G)^3 ≤ envelope1514 G ∧
      ∀ j ≤ G, reserved (primes1514 pr) (finrank ℚ E) (denom1514 d) (p₀ G) G j =
        baseWidth1514 d pr p₀ G - (j:ℝ)*reserveDepth d p₀ G := by
  have hq : Erdos366.BatchGate.PrimeSet (primes1514 pr) := by
    intro q hq
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hq
    exact z.property
  have he : 0 < finrank ℚ E := finrank_pos
  have hp : ∀ᶠ G in atTop, (p₀ G).Prime := hs.2.mono fun _ h => h.1
  have hb : Tendsto (fun G => baseWidth1514 d pr p₀ G / (G:ℝ)^100) atTop (𝓝 1) :=
    Erdos366.WidthRange.initial _ hq he (denomPos1514 d) hp hs.1
  refine ⟨hb,?_⟩
  filter_upwards [hp,(rounded_sizes (denomPos1514 d) hp hs.1).2.2,
    hb.eventually (lt_mem_nhds zero_lt_one),
    hb.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),eventually_gt_atTop 0]
    with G prime big lo hi hg
  have h₀ : 0 < (G:ℝ)^100 := by positivity
  have h₁ : 0 ≤ baseWidth1514 d pr p₀ G := by
    have hl := (lt_div_iff₀ h₀).mp lo
    simpa using hl.le
  refine ⟨big.1,?_,h₁,upper1514 d pr p₀ hg hi.le,?_⟩
  · unfold reserveDepth; exact mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
  · intro j hj
    unfold baseWidth1514
    rw [expansion hq prime.pos (hj.trans big.1),expansion hq prime.pos (Nat.zero_le _),
      Nat.cast_zero,zero_mul,sub_zero]
    rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.baseWidth1514
#print axioms Erdos366.Skeleton.Neutral.envelope1514
#print axioms Erdos366.Skeleton.Neutral.entry1514
#print axioms Erdos366.Skeleton.Neutral.upper1514
#print axioms Erdos366.Skeleton.Neutral.initial1514
