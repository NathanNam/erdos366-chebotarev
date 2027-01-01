import SK1586End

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
open scoped BigOperators Asymptotics
set_option maxHeartbeats 14500000
set_option maxRecDepth 25000

variable (Good : ∀ G : ℕ, Run1530 d sys p₀ pr cap Z C shape current G → Prop)

def selection1591 : Prop :=
    ∃ (N : ℕ) (r : ∀ G : ℕ, N ≤ G → Run1530 d sys p₀ pr cap Z C shape current G)
      (s : ∀ G : ℕ, List (Move1493Wide d G cap)),
      (∀ G (hG : N ≤ G), Good G (r G hG)) ∧
      (∀ G, 0 < G → (s G).length < G) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop, ∀ hG : N ≤ G,
        let Q := offers1530 d sys p₀ pr cap Z C shape current (r G hG)
        ∀ j (M : Rows d), Function.Bijective M.mulVec →
        boundedEntries M (Real.exp ((G:ℝ)^4)) →
        ∀ h : Fin (Count d) → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
          discrepancy d (XZ d (Q (s G) j).p) sys p₀ pr M h ≤ ε

omit [IsGalois ℚ E] in
theorem forget1591 (h : selection1591 d sys p₀ pr cap Z C shape current Good) :
    selection1531 d sys p₀ pr cap Z C shape current := by
  obtain ⟨N,r,s,_,hs,hu⟩ := h
  exact ⟨N,r,s,hs,hu⟩

omit [IsGalois ℚ E] in
theorem signs1591 (rep : Represents sys Z) (hc : 1 ≤ C)
    (lo hi : ℕ → ℝ) (small : Tendsto (fun G => (hi G-lo G)/(G:ℝ)) atTop (𝓝 0))
    (ends : ∀ᶠ G : ℕ in atTop, ∃ r : Run1530 d sys p₀ pr cap Z C shape current G,
      Good G r ∧
      let Q := offers1530 d sys p₀ pr cap Z C shape current r
      (∀ j, lo G ≤ basal1493 d sys p₀ pr (Q [] j) + error1493 d G) ∧
      (∀ (i : Move1493Wide d G cap) t, (i::t).length = G →
        score1493 d sys p₀ pr (Q t i.j) i.M i.h ≤ hi G)) :
    selection1591 d sys p₀ pr cap Z C shape current Good := by
  obtain ⟨N,good⟩ := eventually_atTop.1 (ends.and
    (stop1531 d sys p₀ pr cap Z C shape current rep hc))
  have pick (G : ℕ) (h : N ≤ G) :
      ∃ (r : Run1530 d sys p₀ pr cap Z C shape current G)
        (s : List (Move1493Wide d G cap)),
        Good G r ∧
        let Q := offers1530 d sys p₀ pr cap Z C shape current r
        s.length < G ∧ ∀ j (M : Rows d), Function.Bijective M.mulVec →
        boundedEntries M (Real.exp ((G:ℝ)^4)) →
        ∀ t : Fin (Count d) → ℝ, Antitone t → (∀ i, 0 ≤ t i ∧ t i ≤ cap) →
          discrepancy d (XZ d (Q s j).p) sys p₀ pr M t ≤
            (hi G-lo G)/(G:ℝ) + error1493 d G := by
    obtain ⟨⟨r,keep,h₀,h₁⟩,stop⟩ := good G h
    obtain ⟨s,hs⟩ := stop r (lo G) (hi G) h₀ h₁
    exact ⟨r,s,keep,hs⟩
  choose r t ht using pick
  let s := fun G => if h : N ≤ G then t G h else []
  refine ⟨N,r,s,fun G h => (ht G h).1,?_,?_⟩
  · intro G hG
    dsimp only [s]
    split
    · rename_i h; exact (ht G h).2.1
    · exact hG
  intro ε he
  have lim : Tendsto (fun G => (hi G-lo G)/(G:ℝ) + error1493 d G) atTop (𝓝 0) := by
    simpa only [zero_add] using small.add (vanishes1493 d)
  filter_upwards [lim.eventually (gt_mem_nhds he)] with G bound hG
  intro Q j M hm size h ho hr
  simp only [s,dite_eq_left hG]
  exact ((ht G hG).2.2 j M hm size h ho hr).trans bound.le

omit [IsGalois ℚ E] in
theorem lastOnly1591 (hp : splitSequence E pr p₀) (rep : Represents sys Z) (hc : 1 ≤ C)
    (hi : ℕ → ℝ) (small : Tendsto (fun G => hi G/(G:ℝ)) atTop (𝓝 0))
    (last : ∀ᶠ G : ℕ in atTop, ∃ r : Run1530 d sys p₀ pr cap Z C shape current G,
      Good G r ∧
      let Q := offers1530 d sys p₀ pr cap Z C shape current r
      ∀ (i : Move1493Wide d G cap) t, (i::t).length = G →
        score1493 d sys p₀ pr (Q t i.j) i.M i.h ≤ hi G) :
    selection1591 d sys p₀ pr cap Z C shape current Good := by
  refine signs1591 d sys p₀ pr cap Z C shape current Good rep hc
    (fun _ => -(Count d:ℝ)*(5/4)) hi ?_ ?_
  · simp only [sub_div]
    simpa only [sub_zero] using small.sub
      (tendsto_const_nhds (x := -(Count d:ℝ)*(5/4)) |>.div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  · filter_upwards [last,firstSign1542 d sys p₀ pr cap Z C shape current hp rep hc,
      eventually_ge_atTop 1] with G h h₀ hg
    obtain ⟨r,keep,hr⟩ := h
    refine ⟨r,keep,fun j => ?_,hr⟩
    apply le_trans _ (h₀ r j)
    exact mul_le_mul_of_nonpos_left
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 5) (by norm_num : (0:ℝ) < 4)
        (le_mul_of_one_le_right (by norm_num) (by exact_mod_cast hg : 1 ≤ (G:ℝ))))
      (neg_nonpos.mpr (Nat.cast_nonneg _))

omit [IsGalois ℚ E] in
theorem sweepOnly1591 (hp : splitSequence E pr p₀) (rep : Represents sys Z)
    (hc : 1 ≤ C) (hcap : 0 < cap)
    (scale : Tendsto (fun G => baseWidth1514 d pr p₀ G / (G:ℝ)^100) atTop (𝓝 1))
    (last : ∀ᶠ G : ℕ in atTop, ∃ r : Run1530 d sys p₀ pr cap Z C shape current G,
      Good G r ∧
      ∀ (i : Move1493Wide d G cap) t, (i::t).length = G → ∀ k : Fin (G^40),
        let a := schedule1530 d sys p₀ pr cap Z C shape current r t i.j
        let l := k.val + 1
        let u := fun z : Fin a.p.A × Fin (Count d) => a.p.floor z.1 + i.h z.2
        let b := (𝔼 z, u z) - radius203 G cap
        let lo : Fin a.p.A × Fin (Count d) → ℝ := fun _ => b
        let q := asFactors1497Wide d p₀ pr t a
        let f := value228 (XZ d a.p) sys pr l i.M (debit228 d a.p id sys pr l)
        let F := linear203 (tariff1493 d a.p p₀ i.M (q.width l)) 0
        b ∈ Set.Icc 0 ((G:ℝ)^250) → (∀ z, u z ∈ Set.Icc ((G:ℝ)^6) ((G:ℝ)^250)) →
        f (u ⊔ lo) - f lo ≤ F (u ⊔ lo) - F lo +
          ((Count d:ℝ)*R1586 E G) * (𝔼 z, ((u ⊔ lo) z - lo z)) + (Count d:ℝ)*2) :
    selection1591 d sys p₀ pr cap Z C shape current Good := by
  obtain ⟨hn,hr⟩ := bounds1586 E
  let W := fun g : ℕ => tariffCap1544 d * (g:ℝ)^100
  let hi := fun g : ℕ => budget203 g cap (W g) ((Count d:ℝ)*R1586 E g) ((Count d:ℝ)*2)
  have ec : Tendsto (fun g : ℕ => (Count d:ℝ)*2/(g:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have bound : Tendsto (fun g : ℕ => hi g/(g:ℝ)) atTop (𝓝 0) :=
    rate203 (H:=cap) (e:=fun _ => (Count d:ℝ)*2)
      (R:=fun g => (Count d:ℝ)*R1586 E g) (W:=W) ec (hr.const_mul_left _)
      ((Asymptotics.isBigO_refl (fun g : ℕ => (g:ℝ)^100) atTop).const_mul_left _)
  refine lastOnly1591 d sys p₀ pr cap Z C shape current Good hp rep hc hi bound ?_
  obtain ⟨hw,tari⟩ := tariff1544 d p₀ pr scale
  filter_upwards [last,tari,depth1545 d p₀ hcap,eventually_gt_atTop 0,
    terminalPackets1553 d sys p₀ pr cap Z C shape current]
    with G good tar depthBound hg estimate
  obtain ⟨r,keep,joint⟩ := good
  refine ⟨r,keep,?_⟩
  intro Q i t ht
  let a := schedule1530 d sys p₀ pr cap Z C shape current r t i.j
  apply terminal1543 d sys p₀ pr t a i hg hcap (W:=W G) (R:=R1586 E G) (e:=2)
    (mul_nonneg hw (by positivity)) (hn G)
  intro k
  have hb := depthBound t a i
  have hlen : t.length < G := by simp [← ht]
  exact ⟨tar t a i (k.val+1), fun j c => estimate r t hlen i.j j c (k.val+1) _ hb.1,
    joint i t ht k hb.1 hb.2⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.selection1591
#print axioms Erdos366.Skeleton.Neutral.forget1591
#print axioms Erdos366.Skeleton.Neutral.signs1591
#print axioms Erdos366.Skeleton.Neutral.lastOnly1591
#print axioms Erdos366.Skeleton.Neutral.sweepOnly1591
