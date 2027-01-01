import SK147End
import SK139Frame

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet
open Global366.RealLocal MeasureTheory Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8100
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

omit [IsGalois ℚ E] in
theorem symOrderTotal (he : Even n) (g : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u) :
    ((∑ i, ShortRows.orders d none g u i : ℕ) : ℝ) = (n+1:ℝ)*n*traceProfile u := by
  change ((∑ i : Fin (n+1), Orders.order n (orderAt (1/u))
    (Trace.cut 192 u).toNat i.val : ℕ) : ℝ) = _
  rw [Nat.cast_sum, Fin.sum_univ_eq_sum_range
    (fun i => (Orders.order n (orderAt (1/u)) (Trace.cut 192 u).toNat i:ℝ)) (n+1)]
  simp_rw [Orders.trace_order (by norm_num : (5:ℝ) ≤ 192) hu he]
  exact Orders.order_sum n (orderAt (1/u)) (Trace.cut 192 u:ℝ)

theorem symIntegral (he : Even n) (f : ℝ → ℝ) :
    (∑ g : Gal(E/ℚ), ∫ u in Set.Ioi (0:ℝ),
      ((∑ i, ShortRows.orders d none g u i : ℕ) : ℝ) / f u) =
    (Module.finrank ℚ E:ℝ) * ((n+1:ℝ)*n * ∫ u in Set.Ioi (0:ℝ), traceProfile u / f u) := by
  have eq (g : Gal(E/ℚ)) : (∫ u in Set.Ioi (0:ℝ),
      ((∑ i, ShortRows.orders d none g u i : ℕ) : ℝ) / f u) =
      (n+1:ℝ)*n * ∫ u in Set.Ioi (0:ℝ), traceProfile u / f u := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [symOrderTotal d he g ht, mul_div_assoc]
  simp_rw [eq]
  rw [sum_const,card_univ,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,nsmul_eq_mul]

theorem deltaSym (_hn : 0 < n) (he : Even n) :
    ShortRows.delta d none = (n:ℝ)*Fixed.intervalR := by
  rw [ShortRows.delta, R, symIntegral d he (fun u => u^2), trace_R.2, ShortRows.size,
      Nat.cast_succ]
  have hp : 0 < Module.finrank ℚ E := Module.finrank_pos
  rw [div_eq_iff (by positivity)]
  ring

theorem logSym (_hn : 0 < n) (he : Even n) :
    graphB d none = (Module.finrank ℚ E:ℝ)*(n+1:ℝ)*(n*Fixed.intervalB) := by
  rw [graphB, B, symIntegral d he (fun u => u), trace_B.2]
  ring

omit [IsGalois ℚ E] in
theorem scalarTotal (i : S) :
    (fun (g : Gal(E/ℚ)) u => ∑ j, ShortRows.orders d (some i) g u j) = d.scalar i := by
  funext g u
  change (∑ _j : Fin 1, d.scalar i g u) = d.scalar i g u
  simp

omit [IsGalois ℚ E] in
theorem deltaSingle (i : S) :
    ShortRows.delta d (some i) = R (d.scalar i) / (Module.finrank ℚ E:ℝ) := by
  rw [ShortRows.delta, scalarTotal, ShortRows.size, Nat.cast_one, mul_one]

omit [IsGalois ℚ E] in
theorem logSingle (i : S) : graphB d (some i) = B (d.scalar i) := by
  rw [graphB,scalarTotal]

end
end Erdos366.Skeleton.Neutral
