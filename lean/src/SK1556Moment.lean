import SK1552End
import SK213End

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


open scoped BigOperators NumberField NNRat
set_option maxHeartbeats 3400000
set_option maxRecDepth 12600

omit [IsGalois ℚ E]
open Global366.GainLink.Packet

variable (p : Plan d G) (b : Fin (batch G))

def output1556 (σ : E →+* ℂ) (i : Fin p.A × Alphabet d)
    (x : (p.pkt i.1 i.2).Ω) : ℂ := σ ((p.pkt i.1 i.2).value b x)

theorem moment1556 (w : Fin p.A × Alphabet d → ℝ) (h : ℝ)
    (hb : ∀ (i : Fin p.A × Alphabet d) y (σ : E →+* ℂ),
      ‖σ ((p.pkt i.1 i.2).value b y)‖ ≤ w i * Real.exp h) :
    ∀ σ i, (𝔼 x, ‖output1556 d p b σ i x‖^2) ≤ (w i * Real.exp h)^2 := by
  intro σ i
  exact Finset.expect_le Finset.univ_nonempty fun x _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hb i x σ) 2

open Module Erdos366.QuotientTerm Erdos366.ShadowGate Erdos366.ShadowHeight Erdos366.SameGate
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1530 d sys p₀ pr cap Z C shape current G) {K : ℝ}

theorem liveMoment1556 (hs : sharpRun1552 d sys p₀ pr cap Z C shape current K r)
    (t : List (Move1493Wide d G cap)) (j : Fin (G^2)) (h₀ h : ℝ) :
    let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
    ∀ (w : Fin q.p.A × Alphabet d → ℝ)
      (a : Fin q.p.A × Alphabet d → L → ℝ),
      (∀ i l, 3*(Real.log G)^3 + (h₀ + a i l) ∈ capSet1552
        (liveCell1552 d sys p₀ pr cap Z C shape current r t j i.1 i.2).leaf l) →
      (∀ i, Real.exp (Erdos366.ShadowHeight.total (a i) r.tree + ((nodes r.tree:ℝ)+1)*h₀ +
        lossFactor (nodes r.tree) (finrank ℚ E) K (primes1514 pr) * (Real.log G)^5) ≤
        w i * Real.exp h) →
      ∀ b σ i, (𝔼 x, ‖output1556 d q.p b σ i x‖^2) ≤ (w i * Real.exp h)^2 := by
  intro q w a ha hw b
  apply moment1556 d q.p b w h
  intro i y σ
  exact (liveBound1552 d sys p₀ pr cap Z C shape current r hs t j i.1 i.2 (a i) h₀
    (ha i) y b σ).trans (hw i)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.output1556
#print axioms Erdos366.Skeleton.Neutral.moment1556
#print axioms Erdos366.Skeleton.Neutral.liveMoment1556
