import SK1743End
import SK1732End
import SK1650End
import SK1585Prime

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


open Erdos366.Skeleton.BasisUse Erdos366.BatchGate Erdos366.RingGate
open Global366.GainLink Global366.RealLocal
open Real
open scoped NumberField BigOperators
set_option maxHeartbeats 2250000
set_option maxRecDepth 18500

open Global366.GainLink.Packet
local notation "Y₀" => Extra (Padded d)

open Erdos366.QuotientTerm
local notation "D₀" => blank1593 d Y₀
local notation "F₀" => Alphabet d ⊕ Y₀

open Erdos366.Skeleton.Prime

theorem loss1744 (primes : PrincipalIntervals) (hi : Imaginary E) (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L)
    (cur : ∀ {m : ℕ} (p : Plan D₀ m), p.current = current → currentBands D₀ p)
    (hp : splitSequence E pr p₀) (hc : 0 < cap) (rep : Erdos366.PacketCosts.Represents sys Z)
    (hC : 1 ≤ C) (K : ℝ)
    (f : ∀ G : ℕ, Fin (G^2) → Plan D₀ G)
    (live : ∀ᶠ G : ℕ in atTop, ∃ (r : Run1530 D₀ sys p₀ pr cap Z C shape current G)
       (t : List (Move1493Wide D₀ G cap)), sharpRun1552 D₀ sys p₀ pr cap Z C shape current K r ∧
        t.length < G ∧ ∀ j, f G j = (schedule1530 D₀ sys p₀ pr cap Z C shape current r t j).p)
    (upper : candidateUpper1529 D₀ sys p₀ pr cap (fun G j => XZ D₀ (f G j))) :
    candidateLoss d sys p₀ pr cap (fun G j => XZ d (retain1595 d Y₀ (f G j))) := by
  obtain ⟨bound,err,_,_,comp⟩ :=
    comparison1650 d sys p₀ pr cap Z C shape current hp hc rep hC K f live upper
  intro h ha hh ε he
  filter_upwards [eventually_gt_atTop (0:ℕ), live,
    primes1732 pr p₀ (Count d) primes hi hp, comp h ha hh ε he,
    contrast1743 d sys p₀ pr cap Z C shape current hp K hC cur hc (ε/2)
      (div_pos he (by norm_num))] with G hG run pq transfer lower
  obtain ⟨r,t,sharp,ht,eq⟩ := run
  obtain ⟨q,hq,inj⟩ := pq
  obtain ⟨v,hv,sp,lo,_⟩ := prime1585 D₀ sys p₀ pr cap Z C shape current r
  let j₀ : Fin (G^2) := ⟨0,by positivity⟩
  intro M hm
  obtain ⟨R,U,T,data,finish⟩ := transfer M hm q hq
  have hlog : (G:ℝ)^6/2 ≤ log v.resPrime.val :=
    (half_le_self (by positivity : 0 ≤ (G:ℝ)^6)).trans lo
  have layer := fun j => layers1723 d
    ((data j).2.2.2 v.resPrime.val v.resPrime.property sp hlog)
  have key := lower r t sharp ht j₀ hv M q R U T h bound (err G) (fun j => (hm j).1.1)
    hq inj (fun j => (data j).1) ha hh layer
  refine finish j₀ v ?_
  intro l _ hl
  rw [funext eq]
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  exact key l hl hκ

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.loss1744
