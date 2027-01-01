import SK1571End
import SK1575History
import SK1556End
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


open Erdos366.QuotientTerm Erdos366.Paths Erdos366.SingleRuns Erdos366.RegisterGate
open Global366.GainLink.Packet
open scoped BigOperators NumberField NNRat
open Real Module
set_option maxHeartbeats 6200000
set_option maxRecDepth 17000

omit [IsGalois ℚ E]

omit [Fintype L] in
theorem fillersNonneg1578 {k e : ℕ} (B : Board L E G k e) :
    0 ≤ fillers1575 B
    := by
  unfold fillers1575
  refine Finset.sum_nonneg fun a _ => List.sum_nonneg fun x hx => ?_
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact Real.log_nonneg ((one_le_div y.2.pos).mpr y.2.order)

theorem moment1578 (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
    (q : Array1497Wide d p₀ t W) (F : ℝ)
    (h : ∀ (b : Fin (batch G)) (σ : E →+* ℂ) (x : Fin q.p.A × Alphabet d)
      (y : (q.p.pkt x.1 x.2).Ω),
      ‖σ ((q.p.pkt x.1 x.2).value b y)‖ ≤
        scale1557 d p₀ t q F x * Real.exp ((G:ℝ)^(1/8:ℝ))) :
    ∀ b σ x, (𝔼 y, ‖output1556 d q.p b σ x y‖^2) ≤
      (scale1557 d p₀ t q F x * Real.exp ((G:ℝ)^(1/8:ℝ)))^2
    := by
  intro b
  exact moment1556 d q.p b (scale1557 d p₀ t q F) ((G:ℝ)^(1/8:ℝ))
    (fun x y σ => h b σ x y)

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

theorem depth1578 (seq : splitSequence E pr p₀) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G),
      let W := baseWidth1514 d pr p₀ G
      let F := W + fillers1575 r.B / (finrank ℚ E:ℝ)
      W ≤ F ∧
      ∀ (t : List (Move1493Wide d G cap)) (q : Array1497Wide d p₀ t W)
        (i : Move1493Wide d G cap), t.length = G-1 →
      ∀ l : ℕ, l ≤ G^40 → ∀ σ z,
        0 ≤ depth1557 d p₀ t q i z F σ + (G:ℝ)^(1/8:ℝ) - Real.log (modulus pr l) ∧
        ModO.repConstant (RingOfIntegers.basis E) * (r.p:ℝ)^(max 1 (Fintype.card L)) ≤
          Real.exp (depth1557 d p₀ t q i z F σ + (G:ℝ)^(1/8:ℝ) - Real.log (modulus pr l)) := by
  filter_upwards [depthLower1571 d pr p₀ seq (initial1514 d pr p₀ seq).1] with G H r
  intro W F
  have hF : W ≤ F := le_add_of_nonneg_right (div_nonneg (fillersNonneg1578 r.B)
    (Nat.cast_nonneg _))
  refine ⟨hF,?_⟩
  intro t q i ht l hl σ z
  obtain ⟨_,_,_,_,_,_,_,upper⟩ := r.joint
  obtain ⟨hD,hZ⟩ := H t q i ht r.p upper l hl F hF σ z
  have corr : depth1557 d p₀ t q i z F σ - Real.log (modulus pr l) ≤
      depth1557 d p₀ t q i z F σ + (G:ℝ)^(1/8:ℝ) - Real.log (modulus pr l) :=
    sub_le_sub (le_add_of_nonneg_right (by positivity)) le_rfl
  exact ⟨hD.trans corr,hZ.trans (Real.exp_le_exp.mpr corr)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fillersNonneg1578
#print axioms Erdos366.Skeleton.Neutral.moment1578
#print axioms Erdos366.Skeleton.Neutral.depth1578
