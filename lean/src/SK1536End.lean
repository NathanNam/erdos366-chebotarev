import SK1536Ring
import SK1536Cell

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
theorem rawSaturation1536 (hp : splitSequence E pr p₀) :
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
      ∀ (v : FinPlace E) (T : ScaledModel v 0), T.testPrice.SameTaps sys.C →
        ∀ h : ℝ, 0 ≤ h → h ≤ (G:ℝ)^300 →
          Asymptotic.const T.U ((batch G:ℝ) * (rootSector r.tree).mass *
            (h * finrank ℚ E * w - (G:ℝ)^(-1:ℝ))) ≤
          Erdos366.ReplaceGate.charge (Erdos366.TwoCuts.actual T b.B b.body)
            (fun _ y => Erdos366.RingGate.reduction A m (b.out y)) h := by
  filter_upwards [actualRing1536 d sys p₀ pr cap Z C shape current hp 2,
    eventually_ge_atTop (2:ℕ)] with G law hg
  intro r c₁ path q l j c i b s d₀ H A m w v T same h hh top
  obtain ⟨z,lab,_,vol,lo,_,all⟩ := law r path q l j c
  obtain ⟨bounds,loss⟩ := all v T same h hh top
  have he : 0 < finrank ℚ E := finrank_pos
  have hc : 0 < fraction (finrank ℚ E) := by unfold fraction; positivity
  obtain ⟨⟨p,raw,_⟩,lower⟩ := bounds.2.2.2 (finrank ℚ E) w _ hc vol lo
  have le := lower p raw
  obtain ⟨k,_,hk⟩ := Erdos366.BillGate.deepest r.tree r.sep
  have dep : 0 < depth r.tree := by rw [← hk,r.level]; exact d.positive k
  have charge := cellPrice1536 b T s r.hb r.hδ m dep h hh top p (by
    convert raw using 1)
  have cost : Erdos366.PacketFamily.budget Unit r.tree G T ≤
      Erdos366.ShadowGate.budget T.U r.tree G 2 (fun _ => 1) := by
    unfold Erdos366.PacketFamily.budget
    rw [Fintype.sum_unique]
    exact Erdos366.ShadowGate.uniform_error he r.ready r.dep.le r.centered
      (Erdos366.PacketFamily.coord_card E G) (.of_forall fun _ => zero_le_one)
  have low := (abs_le.mp (charge.trans cost)).1
  apply Erdos366.Decay105.combine T.U r.tree (A := 1) (S:=outline shape) (h:=h) (e:=finrank ℚ E) (w:=w) hg
    (by rw [show (1:ℝ)+1 = 2 by norm_num]; exact loss)
  rw [show (1:ℝ)+1 = 2 by norm_num]
  apply le_trans (sub_le_sub le (le_refl _))
  rw [sub_eq_add_neg,add_comm]
  exact le_sub_iff_add_le.mp low

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rawSaturation1536
