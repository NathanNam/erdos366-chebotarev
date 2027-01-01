import CofOnce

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
variable {a b M : ℕ} {R : Idx → ℂ} {Z : F} {U : Idx → F} {e : F →ₐ[ℚ] ℂ}
  {V : Idx → Family F} {v : Idx → ℝ}

variable {P S L : Type} [Fintype P] [Fintype S] [Fintype L]

def transferLoss (d : Presentation x y P S L n) :=
  errors d.data x y n / (Module.finrank ℚ F * Orders.J n)

/-- The exact sum of the observed deficit and the actual signed transfer
loss is independent of the presentation at fixed tests and degree. -/
theorem exact_balance (d : Presentation x y P S L n)
    (Y : System F (Module.finrank ℚ F) n) (hnr : Nonrational x y) (ht : Wdata x y T)
    (hy : d.ExactFamily Y T) (hn : 0 < n) (he : Even n) :
    deficit d Y T + transferLoss d =
      GainLink.charge T - GainLink.allowance x y - 6*n/(n+2:ℝ) * Fixed.WQ := by
  have e (r : ℝ) := (deficit_le d Y T hn r).trans
    (approx_iff d Y hnr ht (d.represents hy) hn he r)
  have hq : factor n / Orders.J n = 6*n/(n+2:ℝ) := (Orders.trace_factor hn).1
  rw [← hq]
  unfold transferLoss
  apply le_antisymm
  · have h := (e (GainLink.charge T - GainLink.allowance x y - factor n / Orders.J n * Fixed.WQ -
        errors d.data x y n / (Module.finrank ℚ F * Orders.J n))).mpr (by linarith)
    linarith only [h]
  · linarith only [(e _).mp (le_refl (deficit d Y T))]

theorem realized_loss {r : ℝ} (hnr : Nonrational x y) (ht : Wdata x y T)
    (hn : 0 < n) (he : Even n) (hr : Recorded x y T n ε r) :
    ∃ w : ℝ, w ≤ ε ∧ Recorded x y T n w r ∧
      GainLink.charge T - GainLink.allowance x y = (r + w) + 6*n/(n+2:ℝ) * Fixed.WQ := by
  obtain ⟨P,S,L,p,s,l,d,hreg,hb,Y,hy,rfl⟩ := hr
  have hp : 0 < (Module.finrank ℚ F:ℝ)*Orders.J n :=
    mul_pos (by exact_mod_cast Module.finrank_pos) (by unfold Orders.J; positivity)
  refine ⟨transferLoss d,(div_le_iff₀ hp).mpr hb,
    ⟨P,S,L,p,s,l,d,hreg,?_,Y,hy,rfl⟩,?_⟩
  · exact (div_le_iff₀ hp).mp le_rfl
  · linarith only [exact_balance d Y hnr ht hy hn he]

theorem mean_balance (hnr : ∀ i, Nonrational (lhsMark U i) (rhsMark Z U i))
    {B : Finset Nat.Primes} (ha : allowed B Z U V) (hn : 0 < n) (he : Even n)
    {w : Idx → ℝ}
    (hv : ∀ i, Recorded (lhsMark U i) (rhsMark Z U i) (V i) n (w i) (v i)) :
    ∃ u : Idx → ℝ, (∀ i, u i ≤ w i) ∧
      (∀ i, Recorded (lhsMark U i) (rhsMark Z U i) (V i) n (u i) (v i)) ∧
      gapSum Z U V / 24 = meanDeficit Z U V v + meanDeficit Z U V u +
        (active Z U V).card / (24:ℝ) * (6*n/(n+2:ℝ) * Fixed.WQ) := by
  choose u hu using fun i => realized_loss (hnr i) (ha i).1 hn he (hv i)
  refine ⟨u,fun i => (hu i).1,fun i => (hu i).2.1,?_⟩
  have h := sum_congr (s₁:=active Z U V) rfl (fun i _ => (hu i).2.2)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  rw [sum_active,meanDeficit,meanDeficit,h]
  ring

#check exact_balance
#check mean_balance

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms transferLoss
#print axioms exact_balance
#print axioms realized_loss
#print axioms mean_balance
