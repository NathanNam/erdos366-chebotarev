import FlagScore
import FlagGrowth

/-! Express the integrated metric defect as a sum over input minors, then
derive a RowBounds witness. Norm growth, mass and the energy estimates
remain explicit requirements on one common input. -/
namespace Global366.SlotEnergy.Component
open GainLink GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K P S L : Type} [Field K] [NumberField K] [Fintype P] [Fintype S] [Fintype L]
  {n : ℕ} {x y : K}

namespace Inputs
variable (D : Inputs x y P S L n)

def pair (g : Aut K) (u : ℝ) (hu : 0 < u) (k : ℕ) (hk : 0 < k) :
    Pairing (fun j => counts D.marked j g u) (finalOrders D.scalar n g u) k :=
  Fintype.equivOfCardEq (Fintype.card_congr (D.flag.rows.basis g u hu k hk).reindex)

def cost (g : Aut K) (u : ℝ) :=
  if h : 0 < u then
    rawSlot D.flag.old x y D.flag.c D.flag.d g (fun j => counts D.marked j g u)
      (finalOrders D.scalar n g u) (D.pair g u h)
  else 0

theorem cost_eq (g : Aut K) {u : ℝ} (hu : 0 < u) :
    D.build.rows.slotLog g u = D.cost g u := by
  rw [cost,dite_eq_left hu]
  exact at_slot D.flag.form g u hu (D.pair g u hu)

def defect :=
  ∑ g : Aut K, ∑ m ∈ range D.mesh.N, (D.cost g (D.mesh.z m) -
    GainLink.piece x y n g (D.mesh.z m)) * (1/D.mesh.z m - 1/D.mesh.z (m+1))

theorem defect_eq :
    D.build.rows.logdet - metricInfinity x y n (fun _ _ _ => 0) = D.defect := by
  refine (metric_gap D.mesh D.flag.rows D.step D.scalarStep D.regular x y (fun _ _ _ => 0)).trans ?_
  unfold defect
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro m hm
  have hz := D.mesh.positive.trans_le (D.mesh.increasing.monotoneOn
    (Nat.zero_le _) (mem_range.mp hm).le (Nat.zero_le _))
  rw [← D.cost_eq g hz]
  rfl

variable [IsGalois ℚ K]

theorem defect_upper (ε : ℝ) (he : ∀ g m, m < D.mesh.N →
    D.cost g (D.mesh.z m) - GainLink.piece x y n g (D.mesh.z m) ≤ ε) :
    D.defect ≤ (Module.finrank ℚ K : ℝ) * (ε * (1/D.mesh.z 0 - 1/D.mesh.z D.mesh.N)) := by
  rw [← D.defect_eq]
  apply presentation_gap D.build D.regular ε
  intro g m hm
  have hh : m < D.mesh.N := hm
  have hz := D.mesh.positive.trans_le (D.mesh.increasing.monotoneOn
    (Nat.zero_le _) hh.le (Nat.zero_le _))
  change D.build.rows.slotLog g (D.mesh.z m) - GainLink.piece x y n g (D.mesh.z m) ≤ ε
  rw [D.cost_eq g hz]
  exact he g m hh

end Inputs
end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.Inputs.cost_eq
#print axioms Global366.SlotEnergy.Component.Inputs.defect_eq
#print axioms Global366.SlotEnergy.Component.Inputs.defect_upper
