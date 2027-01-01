import SK1557Predict
import SK1557Scale
import SK1557Balance
import SK1530Run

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


open Erdos366.QuotientTerm Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 8500000
set_option maxRecDepth 26000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

omit [IsGalois ℚ E] in
theorem schedule1557 (r : Run1530 d sys p₀ pr cap Z C shape current G)
    (t : List (Move1493Wide d G cap)) (i : Move1493Wide d G cap)
    (F : ℝ) (σ : E →+* ℂ) :
    let q := schedule1530 d sys p₀ pr cap Z C shape current r t i.j
    ∀ z : Fin q.p.A × Fin (Count d),
    ∃ (c : Fin q.p.A × Fin (Count d) → ℂ) (v : Fin q.p.A × Alphabet d → ℂ),
      (∀ y, c y ≠ 0 → rank1543 d p₀ t q y < rank1543 d p₀ t q z) ∧
      (∀ x, σ ((q.p.mix z.1 x.1 * i.M z.2 x.2 : 𝓞 E) : E) =
        (∑ y, c y * σ ((q.p.mix y.1 x.1 * i.M y.2 x.2 : 𝓞 E) : E)) + v x) ∧
      (∑ x, ‖v x‖^2 * scale1557 d p₀ t q F x ^ 2) ≤
        Real.exp (depth1557 d p₀ t q i z F σ)^2 := by
  intro q z
  exact predict1557 d p₀ t q i z F (fun _ _ => rfl) σ

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.schedule1557
