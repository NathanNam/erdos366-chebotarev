import SK1584End
import SK1588End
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


open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 2200000
set_option maxRecDepth 20500

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

open Erdos366.Rho Erdos366.SplitDigits Erdos366.BatchGate Erdos366.Columns
open OAI.NumberTheory.Beal.Profile WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Module Finset
open Erdos366.RawPacket
open Erdos366.LinearGate

theorem terminalSweep1589 (seq : splitSequence E pr p₀) (K : ℝ) (hc : 1 ≤ C)
    (cur : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) :
    ∀ᶠ G : ℕ in atTop, ∀ r : Run1530 d sys p₀ pr cap Z₀ C shape current G,
      sharpRun1552 d sys p₀ pr cap Z₀ C shape current K r →
      ∀ (i : Move1493Wide d G cap) t, (i::t).length = G → ∀ k : Fin (G^40),
        let a := schedule1530 d sys p₀ pr cap Z₀ C shape current r t i.j
        let l := k.val + 1
        let u := fun z : Fin a.p.A × Fin (Count d) => a.p.floor z.1 + i.h z.2
        let b := (𝔼 z, u z) - radius203 G cap
        let lo : Fin a.p.A × Fin (Count d) → ℝ := fun _ => b
        let q := asFactors1497Wide d p₀ pr t a
        let f := value228 (XZ d a.p) sys pr l i.M (debit228 d a.p id sys pr l)
        let F := linear203 (tariff1493 d a.p p₀ i.M (q.width l)) 0
        b ∈ Set.Icc 0 ((G:ℝ)^250) → (∀ z, u z ∈ Set.Icc ((G:ℝ)^6) ((G:ℝ)^250)) →
        f (u ⊔ lo) - f lo ≤ F (u ⊔ lo) - F lo +
          ((Count d:ℝ)*R1586 E G) * (𝔼 z, ((u ⊔ lo) z - lo z)) + (Count d:ℝ)*2 := by
  filter_upwards [coordinate1588 d sys p₀ pr cap Z₀ C shape current seq K hc cur,
    eventually_gt_atTop (0:ℕ)] with G step hg r sharp i t ht k a l u b lo q f F hb hu
  obtain ⟨o,rank,anti⟩ := order1543 d p₀ t a i
  obtain ⟨v,hv,_⟩ := prime1585 d sys p₀ pr cap Z₀ C shape current r
  let w := fun z : Fin a.p.A × Fin (Count d) =>
    q.width l z.1 + selectedWidth187 d p₀ G i.M z.2
  refine actualSweep1584 d sys p₀ pr cap Z₀ C shape current r t i.j l i.M v (R1586 E G)
    hg lo (u ⊔ lo) w o le_sup_right (fun _ _ h => sup_le_sup (anti h) le_rfl) ?_
  intro κ hk Z
  obtain ⟨P,hP,hstep⟩ := step r t i ht hv Z hk sharp
  refine ⟨P,hP,?_⟩
  intro z V hP' hM hp old earlier
  refine hstep l k.isLt z.1 z.2 V (a:=b) (u:=(u ⊔ lo) z.1) hb.1
    le_sup_right (sup_le (hu z.1).2 hb.2) hP' hM hp ?_ old
  exact fun y hy => earlier (y,z.2) (rank _ _ hy)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.terminalSweep1589
