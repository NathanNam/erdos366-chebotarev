import AbelRange

/-! Add a normalized tolerance to the actual sum of local lengths, at the
constant reciprocal operator weight. The equivalence holds for either sign. -/
namespace Global366.SlotEnergy.Component
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open MeasureTheory Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]
  {x y : K} {T : Family K} {n : ℕ}

theorem approx_frame_iff (d : Data (Packet.Aut K) P S L)
    (Y : System K (Module.finrank ℚ K) n) (x y : K) (T : Family K)
    (he : Even n) (hm : MassConditions d n) (r : ℝ) :
    (let e : ℝ := Module.finrank ℚ K
     let Δ := n * Fixed.intervalR
     let Bsym := e * (n+1:ℝ) * (n * Fixed.intervalB)
     lhs Y + scalarContact d ≤
       Δ * (Bsym - e * gram n) + scalarTerm d e +
       e * (∑' p, metricFlags T n p) + packetTerm d e (fieldDisc K) +
       (d.logdet + Real.log d.Λ * ∑ j, R (packet d j)) + r) ↔
      lhs Y ≤ rhs x y T n + (errors d x y n + r) := by
  have hbal := square_balance he hm.levels hm.packets hm.scalars
  rw [← Nat.card_eq_fintype_card,show Nat.card (Packet.Aut K) = Module.finrank ℚ K from
    IsGalois.card_aut_eq_finrank ℚ K] at hbal
  have ha := costs_cancel d (Module.finrank ℚ K) (fieldDisc K) (Packet.target K n)
    (metricInfinity x y n (fun _ _ _ => 0)) (squareIntegral n) hbal
  unfold Packet.target at ha
  unfold rhs errors Packet.target
  dsimp only
  constructor <;> intro h <;> linarith only [ha,h]

variable (d : Presentation x y P S L n) (Y : System K (Module.finrank ℚ K) n)

def ApproxLength (T : Family K) (τ : ℝ) : Prop :=
  let e : ℝ := Module.finrank ℚ K
  let Δ := (n:ℝ) * Fixed.intervalR
  let Bsym := e * (n+1:ℝ) * (n * Fixed.intervalB)
  (∑' p, d.lengthPrime Y p) ≤
    Δ * (Bsym - e * gram n) + (∑ k, R (d.scalar k) / e * B (d.scalar k)) +
    e * (∑' p, metricFlags T n p) + d.packetCosts +
    (d.rows.logdet + frameFee (counts d.marked) (fun _ _ => d.Λ⁻¹)) +
    τ * (e * Orders.J n)

theorem approx_zero (T : Family K) :
    ApproxLength d Y T 0 ↔ d.lengthStatement Y T (fun _ _ => d.Λ⁻¹) := by
  simp only [ApproxLength, Presentation.lengthStatement, zero_mul, add_zero]

theorem approx_iff (h : Nonrational x y) (ht : Wdata x y T)
    (hy : RepresentsFamily Y x y T) (hn : 0 < n) (he : Even n) (τ : ℝ) :
    ApproxLength d Y T τ ↔
      GainLink.charge T ≤ GainLink.allowance x y + factor n / Orders.J n * Fixed.WQ +
        errors d.data x y n / (Module.finrank ℚ K * Orders.J n) + τ := by
  have hj : 0 < Orders.J n := by unfold Orders.J; positivity
  have hd : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  have ha := (approx_frame_iff d.data Y x y T he d.mass
    (τ * (Module.finrank ℚ K * Orders.J n))).trans (transfer_iff Y h ht hy hn he _)
  rw [add_div, mul_div_cancel_right₀ _ (mul_pos hd hj).ne', ← add_assoc] at ha
  unfold ApproxLength
  rw [funext (d.lengthPrime_eq Y he),(d.volume_sum Y h ht hy he).tsum_eq,frameFee_const]
  exact ha

#check approx_zero
#check approx_iff

end
end Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component
#print axioms approx_frame_iff
#print axioms ApproxLength
#print axioms approx_zero
#print axioms approx_iff
