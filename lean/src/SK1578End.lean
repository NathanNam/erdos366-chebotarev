import SK1578Value
import SK1575End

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


open Erdos366.QuotientTerm Erdos366.SingleRuns
open Global366.GainLink.Packet
open scoped BigOperators NumberField NNRat
open Module
set_option maxHeartbeats 7800000
set_option maxRecDepth 20500

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

omit [IsGalois ℚ E] in
theorem prices1578 (seq : splitSequence E pr p₀) (K : ℝ)
    (hc : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G),
    sharpRun1552 d sys p₀ pr cap Z C shape current K r →
    ∀ (t : List (Move1493Wide d G cap)), t.length = G-1 → ∀ (j : Fin (G^2)),
    let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
    let W := baseWidth1514 d pr p₀ G
    let F := W + fillers1575 r.B / (finrank ℚ E:ℝ)
    let h := (G:ℝ)^(1/8:ℝ)
    W ≤ F ∧
    (∀ b σ x, (𝔼 y, ‖output1556 d q.p b σ x y‖^2) ≤
      (scale1557 d p₀ t q F x * Real.exp h)^2) ∧
    ∀ (i : Move1493Wide d G cap) (l : ℕ), l ≤ G^40 →
    ∀ z : Fin q.p.A × Fin (Count d),
      (∀ σ, 0 ≤ depth1557 d p₀ t q i z F σ + h - Real.log (modulus pr l)) ∧
      (∀ σ, ModO.repConstant (RingOfIntegers.basis E) * (r.p:ℝ)^(max 1 (Fintype.card L)) ≤
        Real.exp (depth1557 d p₀ t q i z F σ + h - Real.log (modulus pr l)))
    := by
  filter_upwards [depth1578 d sys p₀ pr cap Z C shape current seq,
    column1575 d sys p₀ pr cap Z C shape current seq K hc,
    eventually_gt_atTop (0:ℕ)] with G hd hp hg r hs t ht j
  intro q W F h
  obtain ⟨hf,hsafe⟩ := hd r
  have he : t.length + 1 = G := by omega
  refine ⟨hf,moment1578 d p₀ t q F (hp r hs t he j),?_⟩
  intro i l hl z
  exact ⟨fun σ => (hsafe t q i ht l hl σ z).1,fun σ => (hsafe t q i ht l hl σ z).2⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prices1578
