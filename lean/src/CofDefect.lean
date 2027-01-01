import CofLength

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open MeasureTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  {x y : F} {T : Family F} {n : ℕ} {ε τ : ℝ}

variable {P S L : Type} [Fintype P] [Fintype S] [Fintype L]

def deficit (d : Presentation x y P S L n) (Y : System F (Module.finrank ℚ F) n)
    (T : Family F) : ℝ :=
  let e : ℝ := Module.finrank ℚ F
  let Δ := (n:ℝ) * Fixed.intervalR
  let Bsym := e * (n+1:ℝ) * (n * Fixed.intervalB)
  ((∑' p, d.lengthPrime Y p) -
   (Δ * (Bsym - e * gram n) + (∑ k, R (d.scalar k) / e * B (d.scalar k)) +
    e * (∑' p, metricFlags T n p) + d.packetCosts +
    (d.rows.logdet + frameFee (counts d.marked) (fun _ _ => d.Λ⁻¹)))) /
    (e * Orders.J n)

theorem deficit_le (d : Presentation x y P S L n) (Y : System F (Module.finrank ℚ F) n)
    (T : Family F) (hn : 0 < n) (τ : ℝ) :
    deficit d Y T ≤ τ ↔ ApproxLength d Y T τ := by
  have h : 0 < (Module.finrank ℚ F:ℝ)*Orders.J n := mul_pos (by exact_mod_cast Module.finrank_pos) (by unfold Orders.J; positivity)
  unfold deficit ApproxLength
  dsimp only
  rw [div_le_iff₀ h,sub_le_iff_le_add']

/-- Each number in the sum comes from actual rows and exact local data. -/
def Recorded (x y : F) (T : Family F) (n : ℕ) (ε v : ℝ) : Prop :=
  ∃ (P S L : Type) (_ : Fintype P) (_ : Fintype S) (_ : Fintype L)
    (d : Presentation x y P S L n), d.Regular ∧
    errors d.data x y n ≤ ε * (Module.finrank ℚ F * Orders.J n) ∧
    ∃ Y : System F (Module.finrank ℚ F) n, d.ExactFamily Y T ∧ v = deficit d Y T

theorem record_exists (ht : Wdata x y T) (ha : AtCost x y n ε) :
    ∃ v, Recorded x y T n ε v := by
  obtain ⟨P,S,L,p,s,l,d,hr,hb⟩ := ha
  obtain ⟨Y,hy⟩ := d.exact_family ht
  exact ⟨_,P,S,L,p,s,l,d,hr,hb,Y,hy,rfl⟩

theorem record_bound {v : ℝ} (hnr : Nonrational x y) (ht : Wdata x y T)
    (hn : 0 < n) (he : Even n) (hv : Recorded x y T n ε v) :
    GainLink.charge T - GainLink.allowance x y ≤ v + (0.023835 + ε) := by
  obtain ⟨P,S,L,p,s,l,d,_,hb,Y,hy,rfl⟩ := hv
  have hq := (approx_iff d Y hnr ht (d.represents hy) hn he _).mp
    ((deficit_le d Y T hn _).mp le_rfl)
  have hp : 0 < (Module.finrank ℚ F:ℝ)*Orders.J n := mul_pos (by exact_mod_cast Module.finrank_pos) (by unfold Orders.J; positivity)
  have hd := (div_le_iff₀ hp).mpr hb
  have hj : 0 ≤ factor n / Orders.J n := by unfold RealLocal.factor Orders.J; positivity
  have htr : factor n / Orders.J n < 6 := (Orders.trace_factor hn).2
  linarith only [hq, hd, htr,
    mul_le_mul_of_nonneg_left Fixed.source_limit hj]

theorem record_nonpos (hc : LengthComparison) (hi : Imaginary F)
    {v : ℝ} (hnr : Nonrational x y) (ht : Wdata x y T) (hs : SlotStable x y T)
    (hn : 0 < n) (he : Even n) (hv : Recorded x y T n ε v) : v ≤ 0 := by
  obtain ⟨P,S,L,p,s,l,d,hr,_,Y,hy,rfl⟩ := hv
  apply (deficit_le d Y T hn 0).mpr
  apply (approx_zero d Y T).mpr
  exact hc F hi x y hnr T ht hs n hn he P S L d hr Y (d.represents hy) _
    (weighted_of_operator d.rows d.bound)

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms deficit
#print axioms deficit_le
#print axioms Recorded
#print axioms record_exists
#print axioms record_bound
#print axioms record_nonpos
