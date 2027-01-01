import R18Signed

namespace Erdos366.Transport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Erdos366.Layer Erdos366.Flag OAI.NumberTheory.Beal.Jets NumberField
open Global366 Global366.Jet Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι κ : Type} [Fintype ι] [Fintype κ] {m : ℕ}

/-- Extend the one-step power law to all signed real shifts. Dividing by p
restores the translation law of the old cost, so uniqueness applies. -/
theorem signed_power (τ σ : ι → Layer.Slot p E) (q : ι → ℕ) (F G : Coordinates p E m)
    (b : ι → Fin m → E) (hb : Independent τ b) (hc : Independent σ b)
    (h : ∀ (u : Fin m → Tilt p), (∀ j, u j ≠ 0) →
      volume σ q G (fun j => u j ^ p.val) b = (p.val:ℝ) * volume τ q F u b)
    (d : Fin m → ℝ) :
    signedCost σ q G b (fun j => (p.val:ℝ)*d j) = (p.val:ℝ) * signedCost τ q F b d := by
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  let A := fun x : Fin m → ℝ => signedCost σ q G b (fun j => (p.val:ℝ)*x j) / p.val
  obtain ⟨base,mono,_,_,translate⟩ := signed_laws σ q G b hc
  have eq : A = signedCost τ q F b := by
    apply signed_unique τ q F b hb
    · intro u hu
      have he : (fun j => (p.val:ℝ)*nu p (u j)) = fun j => nu p (u j ^ p.val) :=
        funext fun j => (Cyclic.grid_power p (u j) p.val).symm
      unfold A
      rw [he, base _ (fun j => pow_ne_zero _ (hu j)), h u hu, mul_div_cancel_left₀ _ hp.ne']
    · intro x y hxy
      exact div_le_div_of_nonneg_right (mono (fun j => mul_le_mul_of_nonneg_left (hxy j) hp.le)) hp.le
    · intro x s
      unfold A
      simp only [mul_add]
      rw [translate _ ((p.val:ℝ)*s)]
      field_simp
  exact (div_eq_iff hp.ne').mp (congrFun eq d) |>.trans (mul_comm _ _)

/-- Relabel an entire list, retaining its shifts, orders and coordinate map. -/
theorem signed_reindex (e : κ ≃ ι) (τ : ι → Layer.Slot p E) (q : ι → ℕ)
    (F : Coordinates p E m) (b : ι → Fin m → E) (hb : Independent τ b) (d : Fin m → ℝ) :
    signedCost (τ ∘ e) (q ∘ e) F (b ∘ e) d = signedCost τ q F b d := by
  obtain ⟨base,mono,_,_,translate⟩ :=
    signed_laws (τ ∘ e) (q ∘ e) F (b ∘ e) (independent_reindex e τ b hb)
  have he : orderSum (q ∘ e) = orderSum q := Equiv.sum_comp e (fun i => (q i : ℝ))
  rw [he] at translate
  exact congrFun (signed_unique τ q F b hb _ (fun u hu =>
    (base u hu).trans (volume_reindex e τ q F u b hu hb)) mono translate) d

end
end Erdos366.Transport
