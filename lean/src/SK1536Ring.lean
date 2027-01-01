import SK1530End
import SK266End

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


open Erdos366.QuotientTerm Erdos366.RawPacket Erdos366.AlignGate
open Erdos366.MomentProof Erdos366.RingGate Erdos366.BatchGate
open Erdos366.Length105 Module Global366.GainLink.Packet
open scoped NumberField
set_option maxHeartbeats 7500000
set_option maxRecDepth 17500

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

omit [IsGalois ℚ E] in
theorem actualRing1536 (hp : splitSequence E pr p₀) (a : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G)
      {c₁ : ℝ} (path : List (Move1493Wide d G c₁))
      (q : Array1497Wide d p₀ path (baseWidth1514 d pr p₀ G))
      (l : Fin q.p.A) (j : Fin G) (c : Alphabet d),
      let i := reserveIndex1513 d (put1509 j.val (q.word l) c)
      let b := r.start i
      let s := Erdos366.BatchGate.Places E (insert (p₀ G) (primes1514 pr))
      let d₀ := denom1514 d
      let H := sourceH (primes1514 pr) (p₀ G) d₀ (Erdos366.WidthRange.x d₀ (p₀ G) G)
        (Erdos366.WidthRange.y d₀ G) i.val
      let A := Erdos366.RingGate.actual s r.hb r.δ r.hδ
      let m := Erdos366.BatchGate.lengths s H (p₀ G) (batch G) (Erdos366.LeafScale.digits (finrank ℚ E) d₀ G)
      let w := q.p.width l + (if c ∈ zone1497 d then -reserveDepth d p₀ G else 0)
      ∃ (z : L → ↥s → ℕ) (lab : Erdos366.RingGate.Labels A b.leaf.M b.leaf.L z),
        Erdos366.JointGate.Aligned (outline shape) (Erdos366.SiteGate.offset G)
          (rootSector r.tree) m r.tag z r.tree ∧
        (∑ k, Real.log (Nat.card ↥(b.leaf.L k)) = (batch G:ℝ) * finrank ℚ E * w) ∧
        (∀ v, fraction (finrank ℚ E) * (batch G:ℝ) ≤ m v) ∧
        (∀ v, (m v:ℝ) ≤ ceiling G) ∧
        ∀ (v : FinPlace E) (T : ScaledModel v 0), T.testPrice.SameTaps sys.C →
          ∀ h : ℝ, 0 ≤ h → h ≤ (G:ℝ)^300 →
            Erdos366.RingGate.Bounds T.series (outline shape) G (rootSector r.tree)
              r.tag r.tree m h (ceiling G) lab ∧
            h * finrank ℚ E * w * Erdos366.Decay105.loss (outline shape) (finrank ℚ E) G
              ≤ (G:ℝ)^(-a) := by
  have he : 0 < finrank ℚ E := finrank_pos
  have hd := denomPos1514 d
  have hs : PrimeSet (primes1514 pr) := by
    intro q hq
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hq
    exact z.property
  have prime : ∀ᶠ G : ℕ in atTop, (p₀ G).Prime := hp.2.mono fun _ h => h.1
  obtain ⟨ini,run⟩ := initial1514 d pr p₀ hp
  have cut := Erdos366.Length105.thresholds (S:=primes1514 pr) (p:=p₀)
    he (digits_ratio he hd) ini
  filter_upwards [uniformRing1523 sys (outline shape) 101,run,prime,
    (Erdos366.WidthRange.rounded_sizes hd prime hp.1).2.2, cut,
    Erdos366.Decay105.uniform (outline shape) _ he a, eventually_gt_atTop (0:ℕ)]
    with G ringLaw init hprime xy cuts small hG
  intro r c₁ path q l j c i b s d₀ H A m w
  obtain ⟨hm,z,hz,hl,lp⟩ := r.prices path q l j c
  have lab : Erdos366.RingGate.Labels A b.leaf.M b.leaf.L z := by
    rw [show b.leaf.M = r.N from hm]
    exact hl
  have key : ∀ k v, (z k v:ℝ) = Erdos366.SameGate.share r.tree k * (m v:ℝ) := by
    intro k v
    rw [r.shares]
    exact hz k v
  obtain ⟨f,hf,eq⟩ := Erdos366.SameGate.half_lengths r.sep z
    (fun v => (m v:ℝ)) (fun k _ => key k)
  have fm : f = m := funext (fun v => Nat.cast_injective (R := ℝ) (eq v))
  rw [fm] at hf
  obtain ⟨k,_,hk⟩ := Erdos366.BillGate.deepest r.tree r.sep
  have dep : 0 < depth r.tree := by rw [← hk,r.level]; exact d.positive k
  have layout := Erdos366.AlignGate.aligned r.aligned r.ord r.sep r.labels₀ hf r.all dep
  have vol : ∑ k, Real.log (Nat.card ↥(b.leaf.L k)) = (batch G:ℝ)*finrank ℚ E*w :=
    Erdos366.AlignGate.volume lp d.kraft
  have lo : ∀ v, fraction (finrank ℚ E) * (batch G:ℝ) ≤ m v :=
    Erdos366.Length105.lower (E:=E) (j:=i.val) hs hprime hd (hG.trans_le xy.2) he cuts.1
  have ww : w = baseWidth1514 d pr p₀ G - (i.val:ℝ) * reserveDepth d p₀ G :=
    (totalWidth1513Wide d p₀ path q l j c).symm
  have wpos : 0 ≤ w := by
    rw [ww,← init.2.2.2.2 i.val (Nat.le_of_lt_succ i.isLt)]
    unfold Erdos366.WidthRange.reserved Erdos366.BatchGate.width
    exact add_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (by positivity)
      (Real.log_natCast_nonneg _))
  have wle : w ≤ 2*(G:ℝ)^100 := by
    rw [ww]
    exact (sub_le_self _ (mul_nonneg (by positivity) init.2.1)).trans cuts.2.2
  have hi := Erdos366.Length105.upper ((sum_size lab layout).symm.trans vol) cuts.2.1 wle
  refine ⟨z,lab,layout,vol,lo,hi,?_⟩
  intro v T same h hh top
  have arith : Arithmetic T.series (outline shape) G 101 (rootSector r.tree) A := by
    rw [centred_strip r.centered]
    exact ringLaw v T same _ _ _ A
  have big : 1 ≤ ceiling G :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ batch G from r.hb))
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ G from hG)))
  have lim : ceiling G ≤ (⌈Real.exp ((Real.log G)^2)⌉₊:ℝ) * (G:ℝ)^(101:ℝ) := by
    rw [show (101:ℝ) = ((101:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact le_rfl
  have hn : ∀ v, 0 < m v := by
    intro v
    have hc : 0 < fraction (finrank ℚ E) := by unfold fraction; positivity
    exact Nat.cast_pos.mp ((mul_pos hc (batch_pos G)).trans_le (lo v))
  exact ⟨arith m hn _ big hi lim L r.tag z r.tree layout b.leaf.M b.leaf.L lab h hh,
    small h w hh top wpos wle⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.actualRing1536
