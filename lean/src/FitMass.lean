import DMapCheck
import EnergyTrace
namespace Erdos366.GraphFit
open Erdos366.DMap
open Global366 Global366.SlotEnergy Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange
open Global366.GainLink Global366.GainLink.Packet
open Global366.RealLocal Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith NumberField
open Profile366 Weighted93 Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 15000

open Erdos366.DMapCheck Filter
open scoped Topology ComplexConjugate

variable {F : Type} [Field F] [NumberField F]
  {x y : F} {T : Family F} {n : ℕ}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]

open MeasureTheory

private theorem first_sum {G I : Type} [Fintype G] [Fintype I] {D : Mesh}
    {q : I → Profile G} (hq : ∀ i, D.Step (q i)) :
    ∑ i, R (q i) = ∑ g, ∫ u in Set.Ioi (0:ℝ), (∑ i, (q i g u:ℝ)) / u^2 := by
  simp only [R, sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  rw [integral_finsetSum _ (fun i _ => Mesh.integrable (hq i) g (fun t => t) rfl 2)]

private theorem first_int {G I : Type} [Fintype I] {D : Mesh}
    {q : I → Profile G} (hq : ∀ i, D.Step (q i)) (g : G) :
    IntegrableOn (fun u => (∑ i, (q i g u:ℝ)) / u^2) (Set.Ioi (0:ℝ)) := by
  simp only [sum_div]
  exact integrable_finsetSum _ (fun i _ => Mesh.integrable (hq i) g (fun t => t) rfl 2)

variable [IsGalois ℚ F]

/-- Integrate the first moment of the balanced level counts over all automorphisms. -/
theorem mass_formula (d : Presentation x y P S L n) (he : Even n) :
    massSum d = ((n:ℝ) * Fixed.intervalR) * ((Module.finrank ℚ F:ℝ) * (n+1:ℝ)) +
      ∑ s, R (d.scalar s) := by
  have hb : Balanced (counts d.marked) d.scalar n := d.mass.levels
  rw [massSum, ← sub_eq_iff_eq_add, first_sum d.step, first_sum d.scalarStep,
    ← sum_sub_distrib]
  calc
    _ = ∑ _g : Aut F, ((n+1:ℝ) * n) * Fixed.intervalR := by
      apply sum_congr rfl
      intro g _
      rw [← integral_sub (first_int d.step g) (first_int d.scalarStep g),
        ← trace_R.2, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hb g, ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with u hu hu'
      have H := levels_moment (fun j => counts d.marked j g u) (finalOrders d.scalar n g u)
        (by
          intro b h
          rw [Fintype.sum_sum_type]
          exact hu b h) (fun k => (k:ℝ)) (by simp)
      rw [Fintype.sum_sum_type] at H
      simp only [finalOrders, Sum.elim_inl, Sum.elim_inr] at H
      rw [Fin.sum_univ_eq_sum_range
        (fun i => (Orders.order n (orderAt (1/u)) (Trace.cut 192 u).toNat i : ℝ)) (n+1)] at H
      simp_rw [Orders.trace_order (by norm_num : (5:ℝ) ≤ 192) (show 0 < u from hu') he,
        Orders.order_sum] at H
      simp only [H, traceProfile]
      ring
    _ = _ := by
      rw [sum_const, card_univ, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank, nsmul_eq_mul]
      ring

end
end Erdos366.GraphFit

#print axioms Erdos366.GraphFit.mass_formula
