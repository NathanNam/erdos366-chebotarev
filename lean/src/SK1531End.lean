import SK1530End
import SK1493Chain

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


open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet
set_option maxHeartbeats 7200000
set_option maxRecDepth 13500


open Erdos366.RunFactors Erdos366.QuotientTerm Erdos366.CascadeGate Erdos366.TwoCuts
open Erdos366.BaseChange Erdos366.PacketCosts Erdos366.DigitPrice
open Erdos366.RawPacket Erdos366.ShadowGate Erdos366.UniformStep
open Module Erdos366.LinearGate
open scoped NumberField

open Erdos366.RingGate Erdos366.MomentProof Erdos366.ShadowAngles
open Erdos366.Skeleton.Prime

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

omit [IsGalois ℚ E] in
theorem stop1531 (rep : Represents sys Z) (hc : 1 ≤ C) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G) (lo hi : ℝ),
      let Q := offers1530 d sys p₀ pr cap Z C shape current r
      (∀ j, lo ≤ basal1493 d sys p₀ pr (Q [] j) + error1493 d G) →
      (∀ (i : Move1493Wide d G cap) t, (i::t).length = G →
        score1493 d sys p₀ pr (Q t i.j) i.M i.h ≤ hi) →
      ∃ s : List (Move1493Wide d G cap), s.length < G ∧
        ∀ j (M : Rows d), Function.Bijective M.mulVec →
        boundedEntries M (Real.exp ((G:ℝ)^4)) →
        ∀ h : Fin (Count d) → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
          discrepancy d (XZ d (Q s j).p) sys p₀ pr M h ≤ (hi-lo)/G + error1493 d G := by
  filter_upwards [steps1530 d sys p₀ pr cap Z C shape current rep hc,
    eventually_gt_atTop 0] with G steps hG
  intro r lo hi Q first last
  apply selectLevel1493Wide d sys p₀ pr cap Q hG
  constructor
  · intro u h
    cases u with
    | nil => simp only [List.length_nil] at h; omega
    | cons i t => exact last i t h
  · intro u h j
    cases u with
    | nil => exact first j
    | cons i t => exact steps r i t h j


def selection1531 : Prop :=
    ∃ (N : ℕ) (r : ∀ G : ℕ, N ≤ G → Run1530 d sys p₀ pr cap Z C shape current G)
      (s : ∀ G : ℕ, List (Move1493Wide d G cap)),
      (∀ G, 0 < G → (s G).length < G) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop, ∀ hG : N ≤ G,
        let Q := offers1530 d sys p₀ pr cap Z C shape current (r G hG)
        ∀ j (M : Rows d), Function.Bijective M.mulVec →
        boundedEntries M (Real.exp ((G:ℝ)^4)) →
        ∀ h : Fin (Count d) → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
          discrepancy d (XZ d (Q (s G) j).p) sys p₀ pr M h ≤ ε

omit [IsGalois ℚ E] in
theorem signs1531 (rep : Represents sys Z) (hc : 1 ≤ C)
    (lo hi : ℕ → ℝ) (small : Tendsto (fun G => (hi G-lo G)/(G:ℝ)) atTop (𝓝 0))
    (ends : ∀ᶠ G : ℕ in atTop, ∃ r : Run1530 d sys p₀ pr cap Z C shape current G,
      let Q := offers1530 d sys p₀ pr cap Z C shape current r
      (∀ j, lo G ≤ basal1493 d sys p₀ pr (Q [] j) + error1493 d G) ∧
      (∀ (i : Move1493Wide d G cap) t, (i::t).length = G →
        score1493 d sys p₀ pr (Q t i.j) i.M i.h ≤ hi G)) :
    selection1531 d sys p₀ pr cap Z C shape current := by
  obtain ⟨N,good⟩ := eventually_atTop.1 (ends.and
    (stop1531 d sys p₀ pr cap Z C shape current rep hc))
  have pick (G : ℕ) (h : N ≤ G) :
      ∃ (r : Run1530 d sys p₀ pr cap Z C shape current G)
        (s : List (Move1493Wide d G cap)),
        let Q := offers1530 d sys p₀ pr cap Z C shape current r
        s.length < G ∧ ∀ j (M : Rows d), Function.Bijective M.mulVec →
        boundedEntries M (Real.exp ((G:ℝ)^4)) →
        ∀ t : Fin (Count d) → ℝ, Antitone t → (∀ i, 0 ≤ t i ∧ t i ≤ cap) →
          discrepancy d (XZ d (Q s j).p) sys p₀ pr M t ≤
            (hi G-lo G)/(G:ℝ) + error1493 d G := by
    obtain ⟨⟨r,h₀,h₁⟩,stop⟩ := good G h
    exact ⟨r,stop r (lo G) (hi G) h₀ h₁⟩
  choose r t ht using pick
  let s := fun G => if h : N ≤ G then t G h else []
  refine ⟨N,r,s,?_,?_⟩
  · intro G hG
    dsimp only [s]
    split
    · rename_i h; exact (ht G h).1
    · exact hG
  intro ε he
  have lim : Tendsto (fun G => (hi G-lo G)/(G:ℝ) + error1493 d G) atTop (𝓝 0) := by
    simpa only [zero_add] using small.add (vanishes1493 d)
  filter_upwards [lim.eventually (gt_mem_nhds he)] with G bound hG
  intro Q j M hm size h ho hr
  simp only [s,dite_eq_left hG]
  exact ((ht G hG).2 j M hm size h ho hr).trans bound.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.stop1531
#print axioms Erdos366.Skeleton.Neutral.selection1531
#print axioms Erdos366.Skeleton.Neutral.signs1531
