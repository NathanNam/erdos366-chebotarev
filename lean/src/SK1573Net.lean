import SK1557Balance
import SK1569End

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


open Finset Global366.GainLink.Packet 
open scoped BigOperators NumberField
set_option maxHeartbeats 6300000
set_option maxRecDepth 15500

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
    (q : Array1497Wide d p₀ t W) (i : Move1493Wide d G cap)
    (z : Fin q.p.A × Fin (Count d)) (F h : ℝ) (pr : Finset Nat.Primes) (l : ℕ)
    {H : Type} [Fintype H] (c : slots1557 G → ℝ) (hc : ∀ k, 0 < c k)
    (τ : H → Gal(E/ℚ)) (U : H → Band)

omit [IsGalois ℚ E] in
theorem net1573 (ht : t.length = G-1)
    (hF : (Module.finrank ℚ E:ℝ) * (F-W) = ∑ y, (U y).len) :
    let M := matrix1557 d t i
    let j := row1557 d p₀ t q z
    (∑ σ : E →+* ℂ, (depth1557 d p₀ t q i z F σ + h - Real.log (modulus pr l) +
      Real.log 2 + 7)) - (∑ g : Gal(E/ℚ), ∑ a ∈ tests1569 d M j τ g,
        (height1569 (H:=H) d M j g a:ℝ) * (panel1569 d c hc U a).len) =
      (asFactors1497Wide d p₀ pr t q).width l z.1 +
        selectedWidth187 d p₀ G i.M z.2 + (Module.finrank ℚ E:ℝ)*(h+Real.log 2+7) := by
  intro M j
  have card : Fintype.card (E →+* ℂ) = Module.finrank ℚ E :=
    (Fintype.card_congr (RingHom.equivRatAlgHom E ℂ)).trans (AlgHom.card ℚ E ℂ)
  rw [bill1569 d M j c hc τ U]
  have bal := balance1557 d p₀ t q i z F pr l ht
  rw [hF] at bal
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,card,nsmul_eq_mul]
  unfold M j
  linarith only [bal]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.net1573
