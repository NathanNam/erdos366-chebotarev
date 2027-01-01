import SK1575Exposure
import SK1558End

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
open Erdos366.UniformStep (width)
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 12000000
set_option maxRecDepth 25000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)


omit [IsGalois ℚ E] in
theorem column1575 (seq : splitSequence E pr p₀) (K : ℝ)
    (hc : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G),
    sharpRun1552 d sys p₀ pr cap Z C shape current K r →
    ∀ (t : List (Move1493Wide d G cap)), t.length + 1 = G → ∀ (j : Fin (G^2)),
    let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
    let F := baseWidth1514 d pr p₀ G + fillers1575 r.B / (Module.finrank ℚ E:ℝ)
    ∀ (b : Fin (batch G)) (σ : E →+* ℂ) (x : Fin q.p.A × Alphabet d) (y : (q.p.pkt x.1 x.2).Ω),
      ‖σ ((q.p.pkt x.1 x.2).value b y)‖ ≤
        scale1557 d p₀ t q F x * Real.exp ((G:ℝ)^(1/8:ℝ)) := by
  filter_upwards [column1558 d sys p₀ pr cap Z C shape current seq K] with G hv r hk t ht j
  intro q F b σ x y
  have h := hv r hk t ht.le j x.1 x.2 y b σ
  have hi := terminal1575 d sys p₀ pr cap Z C shape current r hc t ht j x
  rw [hi,Real.exp_add,Real.exp_log (posScale1557 d p₀ t q F x)] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.column1575
