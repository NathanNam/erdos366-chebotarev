import SK1584Fee
import SK1581End
import SK1583End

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
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 2200000
set_option maxRecDepth 20500
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1530 d sys p₀ pr cap Z₀ C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2))

open WindowPrice Finset Module
open Erdos366.RawPacket Erdos366.SourceCost
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable (l : ℕ) (M : Rows d) (v : FinPlace E) (R : ℝ)

theorem actualSweep1584 (hg : 0 < G) :
    let q := schedule1530 d sys p₀ pr cap Z₀ C shape current r t j
    let b := liveCell1552 d sys p₀ pr cap Z₀ C shape current r t j
    let I := cells229 (XZ d q.p) (Fin (Count d))
    ∀ (s u w : Fin q.p.A × Fin (Count d) → ℝ) (o : I ≃ Fin (Fintype.card I)),
    s ≤ u → Antitone (fun k => u (o.symm k).1) →
    (∀ κ : ℝ, 0 < κ → ∀ Z : ScaledModel v κ,
      ∃ P : (Fin q.p.A × Alphabet d) → Read Z.series (fun _ => (XZ d q.p).env),
      (∀ x, (P x).Realizes (fun i =>
        ((b x.1 x.2).body (Z.series.lab i)).comap (fun y => y x))) ∧
      ∀ (i : I) (V : Read Z.series (fun _ => (XZ d q.p).env)),
      (∀ x, P x ≤ V) →
      (XZ d q.p).markers.read Z ≤ V →
      (prefixes (XZ d q.p) pr l).read Z ≤ V →
      Read.tap (up (s i.1)) (fun _ => signal (XZ d q.p) i.1.1 i.2 (M i.1.2)) ≤ V →
      (∀ y : I, o y < o i →
        Read.tap (up (u i.1)) (fun _ => signal (XZ d q.p) y.1.1 y.2 (M y.1.2)) ≤ V) →
      (V ⊔ Read.tap (up (u i.1)) (fun _ => signal (XZ d q.p) i.1.1 i.2 (M i.1.2))).cost - V.cost ≤
        Asymptotic.const Z.U (q.p.out.mass * ((u i.1 - s i.1) * (w i.1 + R)))) →
    let f := value228 (XZ d q.p) sys pr l M (debit228 d q.p id sys pr l)
    f u - f s ≤
      linear203 (fun i => (Count d:ℝ) * w i) 0 u -
      linear203 (fun i => (Count d:ℝ) * w i) 0 s +
      ((Count d:ℝ)*R) * (𝔼 z, (u z - s z)) + (Count d:ℝ)*2 := by
  intro q b I s u w o hle ha H f
  let c := fun i : I => q.p.out.mass * ((u i.1 - s i.1) * (w i.1 + R))
  let e := ∑ _ : Fin q.p.A × Alphabet d, phase1503 E r.tree G
  let D := (XZ d q.p).markers + prefixes (XZ d q.p) pr l
  have ht : (XZ d q.p).background + D = prior228 (XZ d q.p) pr l :=
    (add_assoc _ _ _).symm
  have pure : ((XZ d q.p).background + D).Pure := ht.symm ▸ pure229 d q.p id pr l
  have hwalk := allAtOnce1581 (XZ d q.p).background (row229 (XZ d q.p) M)
    (fun i : I => s i.1) (fun i : I => u i.1) o c sys v D pure
    (fun i => hle i.1) ha (e:=e) (by
      intro κ hk Z
      obtain ⟨P,hP,step⟩ := H κ hk Z
      obtain ⟨w₀,B,h₁,h₂,h₃⟩ := coverCost1583 d sys p₀ pr cap Z₀ C shape current r t j Z P hP
      refine ⟨_,w₀,B,h₁,h₂,h₃,?_⟩
      intro i V hp hd
      unfold D at hd
      rw [Test.read_add,sup_le_iff] at hd
      simp only [rowRead229]
      exact step i V (fun x => (le_sup (f:=P) (mem_univ x)).trans hp) hd.1 hd.2)
  have fee : phase1503 E r.tree G ≤ (batch G:ℝ) * q.p.out.mass * (G:ℝ)^(-2:ℝ) / 4 :=
    Erdos366.TwoCuts.tree_bound finrank_pos r.ready r.dep.le r.centered
      (Erdos366.PacketFamily.coord_card E G)
  rw [ht] at hwalk
  erw [same229 (r:=XZ d q.p) (u:=u), same229 (r:=XZ d q.p) (u:=s)] at hwalk
  have m := hwalk.trans (twice1584 d q.p s u w R fee hg)
  have hn : 0 < normalizer (XZ d q.p) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr q.p.many) (batch_pos G)) q.p.out.mass_pos
  let : Nonempty (Fin (Count d)) := ⟨firstIdx187 d⟩
  have norm := normalized229 (XZ d q.p) s u w R 2
  simp only [Fintype.card_fin] at norm
  unfold f value228
  rw [sub_sub_sub_cancel_right,← sub_div]
  exact (div_le_div_of_nonneg_right m hn.le).trans_eq norm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.actualSweep1584
