import T18Alignment
import T18Select

namespace Erdos366.Transport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer Erdos366.Flag
open scoped TensorProduct
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

open MeasureTheory
variable [IsGalois ℚ E] [Fintype ι] (D : Data p E ι m) (F : Coordinates p E m) (w : Fin m → ℝ)

theorem cost_power (hF : OverBase F) (u : ℝ) (n : ℤ) :
    cost D F w ((p.val:ℝ)^n * u) = (p.val:ℝ)^n * cost D F w u := by
  have nat (r : ℕ) (x : ℝ) : cost D F w ((p.val:ℝ)^r * x) = (p.val:ℝ)^r * cost D F w x := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ',mul_assoc,cost_step _ _ _ hF,ih,mul_assoc]
  rcases n with n|n
  · rw [show Int.ofNat n = (n : ℤ) from rfl,zpow_natCast,nat]
  · rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) from rfl,zpow_neg,zpow_natCast]
    have hp : (p.val:ℝ)^(n+1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.property.ne_zero)
    apply mul_left_cancel₀ hp
    rw [← nat,mul_inv_cancel_left₀ hp,mul_inv_cancel_left₀ hp]

/-- A representative supplies the list only. Apply the weights at the original base u. -/
theorem same_list (u v : ℝ) (he : aligned D u = aligned D v) :
    cost D F w u = Split.localValue (alignedBlock D F v) w u := by
  let := (aligned_finite D u).fintype
  let := (aligned_finite D v).fintype
  let e : aligned D u ≃ aligned D v :=
    ⟨fun x => ⟨x.val, he ▸ x.property⟩, fun x => ⟨x.val,he.symm ▸ x.property⟩,
     fun _ => rfl,fun _ => rfl⟩
  exact signed_reindex e (slots D v) (orders D v) F (rows D v) (free_aligned D v)
    (fun j => u*w j)

theorem cost_lists (a b : ℝ) (ha : 0 < a) : HasLists p E (cost D F w) a b := by
  obtain ⟨J,fin,meas,sing,pick,rep,hp,he⟩ := finite_selector D a b ha
  exact HasLists.selected (fun j => alignedBlock D F (rep j)) (fun _ => w) pick hp
    (fun u hu => same_list D F w u _ (he u hu))

theorem cost_integrable (a b : ℝ) (ha : 0 < a) :
    IntegrableOn (fun u => cost D F w u / u^2) (Set.Ico a b) :=
  aligned_integrable _ _ _ ha (cost_lists D F w a b ha)

/-- Spectral 7698–7703 and 7867–7878. Derive the frequency change and the
selector from the original tagged rows with compact support away from zero. -/
theorem base_band (hF : OverBase F) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ u in Set.Ico a (p.val*a), cost D F w u / u^2) =
      ∫ u in Set.Ico b (p.val*b), cost D F w u / u^2 :=
  band_independent p _ (fun x _ => cost_step D F w hF x) (cost_integrable D F w) a b ha hb

end
end Erdos366.Transport
