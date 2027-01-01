import SK1762Errors
import SK1762Slack
import SK1761End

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
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.DigitLifts
open Erdos366.RunFactors (Added Frame Slot)
open Erdos366.SplitDigits Erdos366.DigitPrice
open Erdos366.Phases Erdos366.GroupOrder Global366.GainLink.Packet
open Erdos366.RawPacket Module
open scoped BigOperators NumberField
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
omit [IsGalois ℚ E] in
theorem liveMean1762 (seq : splitSequence E pr p₀) (m : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G)
    (path : List (Move1493Wide d G cap)), path.length < G → ∀ (j : Fin (G^2)),
    let p := (schedule1530 d sys p₀ pr cap Z C shape current r path j).p
    ∀ (a : Fin p.A) (c : Alphabet d) (i : L),
      frameMean1761 (toFrame1505 (liveCell1552 d sys p₀ pr cap Z C shape current r path j a c)) i ≤
        Real.exp (2 * (omega1558 d p a c (reserveDepth d p₀ G) i + GainLink.fieldDisc E / 2 -
          Real.log (2 * Real.pi * Real.exp 1) / 2 + tiny m G)) := by
  let D := (GainLink.fieldDisc E - Real.log (2*Real.pi*Real.exp 1))/2
  filter_upwards [scale1558 d sys p₀ pr cap Z C shape current seq, small1762 E C m,
    slack1762 d sys p₀ pr cap Z C shape current seq (m+1) D,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop 3)]
    with G H small large hG r path hp j
  intro p a c i
  obtain ⟨one,fixed,hv,_,_⟩ := H r
  let w := residual267 d p a c (reserveDepth d p₀ G)
  let U := recorded1515Wide d p₀ cap (baseWidth1514 d pr p₀ G) r.start current r.B r.t
    (offset1518 d) r.old
  let q := U path j
  let x₀ : Fin G := ⟨path.length,hp⟩
  let word := word1509Wide d p₀ path q (a,c)
  let b := r.start (reserveIndex1513 d word)
  let s := letter1518 d ∘ word
  let k := picks1509Wide d path j
  let N := path.length+1
  let z := frames r.B s r.F r.M (toFrame1505 b) N
  have hg := Nat.zero_lt_of_lt hp
  obtain ⟨_,_,_,_,prices⟩ := r.prices path q a x₀ c
  have hx : q.p.width a + (if c ∈ zone1497 d then -reserveDepth d p₀ G else 0) = w :=
    zone1547 d p a c (reserveDepth d p₀ G)
  have hA : Erdos366.Paths.heightAt ((G:ℝ)^10) (clock r.B s N) +
      ((m+1:ℕ):ℝ)*Real.log G ≤ share d i * w + D := by
    rw [← hx,← totalWidth1513Wide d p₀ path q a x₀ c]
    exact large r s N hp i (reserveIndex1513 d word)
  have start : Erdos366.MomentProof.LogPrices E (share d i*w) (Real.log G)
      ((fromFrame1505 (toFrame1505 b)).leaf.L i) := by
    rw [pack1505,←hx]
    exact prices i
  have hn (U : Labels E L) : 0 ≤ nominal268 U i := by
    unfold nominal268
    refine Finset.sum_nonneg fun x _ => ?_
    split
    · exact Real.log_nonneg ((one_le_div x.2.2.pos).mpr x.2.2.lt.le)
    · exact le_rfl
  have hist := history1547 r.B s k r.F r.M r.valid r.rates (toFrame1505 b) i N hp
  have hl : ((initial r.B s k N).map (Erdos366.Phases.shift r.t)).Perm
        (list1502 G p.κ₀ p.pos (now d p c) ++ list1502 G 1 one_pos (p.old a)) :=
    r.represented path hp j (a,c)
  rw [(hl.map (mark1547 i)).sum_eq,List.map_append,List.sum_append,
    labels1547,labels1547,← both268] at hist
  have toll : (clock r.B s N:ℝ) * toll1547 E G ≤ eta1547 E C G := by
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ toll1547 E G from
      mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    have lim : (clock r.B s N:ℝ) ≤ (N:ℝ) * stride r.B := by
      exact_mod_cast time_limit r.B s N
    exact lim.trans (mul_le_mul (Nat.cast_le.mpr hp) (stride1520 r.B hg r.caps)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hbits : bits1547 z i - bits1547 (toFrame1505 b) i ≤ both268 d p a c i + tiny (m+1) G := by
    rw [sub_le_iff_le_add, add_comm _ (bits1547 _ _), ←add_assoc]
    exact hist.trans (add_le_add le_rfl (toll.trans small.1))
  have he : 1 ≤ (finrank ℚ E:ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank ℚ E)
  have ep := zero_lt_one.trans_le he
  have hK : (bits1547 z i - bits1547 (toFrame1505 b) i) / (finrank ℚ E:ℝ) ≤
      both268 d p a c i / (finrank ℚ E:ℝ) + tiny (m+1) G := by
    refine (div_le_div_of_nonneg_right hbits ep.le).trans ?_
    rw [add_div]
    exact add_le_add le_rfl (div_le_self (by unfold tiny; positivity) he)
  have hM := div_nonneg (show 0 ≤ both268 d p a c i from add_nonneg (hn _) (hn _)) ep.le
  have eq : liveCell1552 d sys p₀ pr cap Z C shape current r path j a c = fromFrame1505 z := rfl
  rw [eq,unpack1505]
  have energy := historyMean1761 r.B s k r.F r.M r.valid r.rates one fixed hv
      (toFrame1505 b) i N hp start
  refine (energy.trans (absorb1762 hG hA hK hM small.2)).trans_eq ?_
  unfold omega1558 w
  congr 1
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.liveMean1762
