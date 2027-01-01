import SK1552Run
import SK1540End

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
set_option maxHeartbeats 14000000
set_option maxRecDepth 22000

variable (r : Run1530 d sys p₀ pr cap Z C shape current G) {K : ℝ}

def liveCell1552 :=
  let start := fun w => toFrame1505 (r.start (reserveIndex1513 d w))
  arr1509Wide d r.B (letter1518 d) r.F r.M start p₀
    (pre1540 d sys p₀ pr cap Z C shape current r)

omit [IsGalois ℚ E] in
theorem frameBound1552 (h : sharpRun1552 d sys p₀ pr cap Z C shape current K r)
    (f : Fin G → Alphabet d) (n : ℕ) :
    sharpFrame1552 K (frames r.B (letter1518 d ∘ f) r.F r.M
      (toFrame1505 (r.start (reserveIndex1513 d f))) n) := by
  induction n with
  | zero =>
    rw [frames,sharpFrame1552,pack1505]
    exact h.2.2.2.2.1 _
  | succ n ih =>
    rw [frames]
    split
    · rw [Erdos366.Paths.inside,dite_eq_left (Nat.lt_succ_self _)]
      exact h.2.2.2.2.2 _ _
    · exact ih

omit [IsGalois ℚ E] in
theorem liveBound1552 (h : sharpRun1552 d sys p₀ pr cap Z C shape current K r)
    (t : List (Move1493Wide d G cap)) (j : Fin (G^2)) :
    let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
    ∀ (a : Fin q.p.A) (c : Alphabet d) (w : L → ℝ) (h₀ : ℝ),
      let b := liveCell1552 d sys p₀ pr cap Z C shape current r t j a c
      (∀ l, 3*(Real.log G)^3 + (h₀ + w l) ∈ capSet1552 b.leaf l) →
      ∀ y i (σ : E →+* ℂ), ‖σ ((q.p.pkt a c).value i y)‖ ≤ Real.exp
        (Erdos366.ShadowHeight.total w r.tree + ((nodes r.tree:ℝ)+1)*h₀ +
          Erdos366.SameGate.lossFactor (nodes r.tree) (finrank ℚ E) K (primes1514 pr)
            * (Real.log G)^5) := by
  intro q a c w h₀ b hw y i σ
  let v := pre1540 d sys p₀ pr cap Z C shape current r t j
  let f := word1509Wide d p₀ t v (a,c)
  have hb : sharp1552 K b.leaf r.tree b.out :=
    frameBound1552 d sys p₀ pr cap Z C shape current r h f (t.length + 1)
  have bound := hb (primes1514 pr) (p₀ G) h.1 h.2.1 h.2.2.1 h.2.2.2.1
    (fun l => h₀ + w l) hw y i σ
  rw [Erdos366.FiniteShadow.shift] at bound
  exact bound

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.liveCell1552
#print axioms Erdos366.Skeleton.Neutral.frameBound1552
#print axioms Erdos366.Skeleton.Neutral.liveBound1552
