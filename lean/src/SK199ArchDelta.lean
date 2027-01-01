import SK149Delta
import DMapRows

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


open Global366.GainLink.Packet Global366.RealLocal MeasureTheory Finset
open Erdos366.DMap

omit [IsGalois ℚ E] in
/-- The project indexes by the exponent i of the first row, whereas
the paper uses the complementary degree n−i. -/
theorem orderSplit199 (g : Gal(E/ℚ)) (u : ℝ) (i : Fin (n+1)) :
    ShortRows.orders d none g u i =
      offsetOrder E n g u + markOrder E g u * i.val := rfl

/-- Integral over the positive half-line for the scalar amount b.
Subtracting half the mark mass is legitimate on this whole domain. -/
theorem offsetIntegral199 (he : Even n) :
    (∫ u in Set.Ioi (0:ℝ), (Orders.offset n (orderAt (1/u)) (Trace.cut 192 u).toNat : ℝ)/u^2) =
      (n:ℝ)*(Fixed.intervalR - 2/3) := by
  have hm : IntegrableOn (fun u : ℝ => orderProfile u / u^2) (Set.Ioi (0:ℝ)) := by
    by_contra h
    have hz := integral_undef h
    rw [order_linear_integral] at hz
    norm_num at hz
  have hd : Set.EqOn
      (fun u : ℝ => (Orders.offset n (orderAt (1/u)) (Trace.cut 192 u).toNat : ℝ)/u^2)
      (fun u : ℝ => (n:ℝ) * (traceProfile u / u^2) -
        ((n:ℝ)/2) * (orderProfile u / u^2)) (Set.Ioi (0:ℝ)) := by
    intro u hu
    change 0 < u at hu
    have ha := Trace.order_le_twice (by norm_num : (5:ℝ) ≤ 192) hu
    have ht := (Trace.cut_bounds 192 u).1
    have hu' : orderAt (1/u) ≤ 2 * (Trace.cut 192 u).toNat := by omega
    dsimp only [traceProfile,orderProfile]
    have hc : ((Trace.cut 192 u).toNat : ℝ) = (Trace.cut 192 u : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg ht]
    rw [Orders.offset_cast he hu',hc]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hd,
    integral_sub (trace_R.1.const_mul _) (hm.const_mul _),
    integral_const_mul,integral_const_mul,trace_R.2,order_linear_integral]
  ring

/-- The mark rate Δ' in the rank-two problem. -/
theorem markDelta199 (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    R (markOrder K) / (2 * (Module.finrank ℚ K : ℝ)) = 2/3 := by
  have hk : 0 < Module.finrank ℚ K := Module.finrank_pos
  change (∑ _g : Gal(K/ℚ), ∫ u in Set.Ioi (0:ℝ), orderProfile u / u^2) / _ = _
  rw [sum_const,card_univ,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,
    nsmul_eq_mul,order_linear_integral]
  field_simp
  ring

theorem offsetDelta199 (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (he : Even n) :
    R (offsetOrder K n) / (Module.finrank ℚ K : ℝ) = (n:ℝ)*(Fixed.intervalR - 2/3) := by
  have hk : 0 < Module.finrank ℚ K := Module.finrank_pos
  unfold R offsetOrder
  rw [sum_const,card_univ,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,
    nsmul_eq_mul,offsetIntegral199 he,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hk.ne')]

/-- Spectral 12315–12318 with the actual trace orders. -/
theorem deltaSplit199 (hn : 0 < n) (he : Even n) :
    ShortRows.delta d none = R (offsetOrder E n) / (Module.finrank ℚ E : ℝ) +
      n * (R (markOrder E) / (2 * (Module.finrank ℚ E : ℝ))) := by
  rw [deltaSym d hn he,offsetDelta199 E he,markDelta199 E]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.orderSplit199
#print axioms Erdos366.Skeleton.Neutral.offsetIntegral199
#print axioms Erdos366.Skeleton.Neutral.markDelta199
#print axioms Erdos366.Skeleton.Neutral.offsetDelta199
#print axioms Erdos366.Skeleton.Neutral.deltaSplit199
