import BQ78Family

namespace Erdos366.BatchGate
open NumberField OAI.NumberTheory.Transcendence.Arith Erdos366.RingGate
open Erdos366.AgreeGate Erdos366.CollisionGate
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {E : Type} [Field E] [NumberField E]

open Finset

/-- Finite alphabet theorem for a completely split prime, arbitrary fixed auxiliary
primes, and simultaneous choices of the widths at all leaves. -/
theorem batch_system {β : Type} {b p : ℕ} [Fact p.Prime] (hb : 0 < b)
    (S : Finset ℕ) (hs : PrimeSet S) (out : p ∉ S) (split : Split E p)
    (r N : β → ℕ) (R : β → ℝ) (hr : ∀ l, r l ≤ b)
    (cand : ∀ l, Candidates E p b (N l) (R l)) :
    let A := baseProduct S
    let s := Places E (insert p S)
    ∃ (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ),
      (∀ σ : E →+* ℂ, ‖σ δ‖ ≤ (((∏ q ∈ insert p S, q^2) / 2 : ℕ) : ℝ) * mass σ) ∧
      Prepared (actual s hb δ h) ∧
      ∃ M : β → Matrix (Fin b) (Fin b) (𝓞 E), (∀ l, MatrixBounds A p (M l)) ∧
        ∀ H : β → ℕ, (∀ l, Supported A p (H l)) →
          ∃ L : β → Set (Fin b → 𝓞 E),
            Labels (actual s hb δ h) M L (fun l => lengths s (H l) p b (r l)) ∧
            ∀ l, Bounds E (H l) p b (r l) (N l) (R l) (L l) ∧
              Real.log (Nat.card ↥(L l)) =
                (b:ℝ) * Module.finrank ℤ (𝓞 E) * width (H l) p b (r l) := by
  intro A s
  have hp := (Fact.out : p.Prime)
  have hA : 0 < A := prod_pos fun q hq => (hs q hq).pos
  have pos : ∀ q ∈ insert p S, 0 < q := by
    intro q hq
    rcases mem_insert.mp hq with rfl|m
    · exact hp.pos
    · exact (hs q m).pos
  obtain ⟨δ,h,bd,prepared⟩ := prepared_small s (insert p S) pos
    (fun v hv => (mem_places _ v).mp hv)
  have above : AboveAll s p := by
    intro v eq
    apply (mem_places _ v).mpr
    rw [eq]
    exact mem_insert_self _ _
  choose M m using fun l =>
    one_leaf s hb (hr l) δ h above split A hA (coprime_prod hs hp out) (R l) (cand l)
  refine ⟨δ,h,bd,prepared b hb,M,fun l => (m l).1,?_⟩
  intro H supported
  choose L good using fun l => (m l).2 (H l) (supported l)
    (support_cover E hs hp out (supported l))
  exact ⟨L,to_labels _ _ _ _ (fun l => (good l).2),fun l =>
    ⟨(good l).1,by rw [(good l).1.1,log_total E (supported l).1 hp.pos hb]⟩⟩

end
end Erdos366.BatchGate
