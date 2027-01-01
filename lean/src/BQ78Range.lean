import BQ78Read
import BQ78Mean

namespace Erdos366.BatchGate
open NumberField OAI.NumberTheory.Transcendence.Arith Erdos366.RingGate
open Erdos366.AgreeGate Erdos366.CollisionGate
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {E : Type} [Field E] [NumberField E]

variable {H b r p : ℕ} [Fact p.Prime]

def targets (E : Type) [Field E] [NumberField E] (p r : ℕ) :=
  (p:ℝ)^(Module.finrank ℤ (𝓞 E)*r)

def Bounds (E : Type) [Field E] [NumberField E] (H p b r N : ℕ)
    (R : ℝ) (L : Set (Fin b → 𝓞 E)) :=
  Nat.card ↥L = total E H p b r ∧
  (∀ x ∈ L, ∀ i σ, ‖(σ : E →+* ℂ) (x i)‖ ≤ ceilingAt p H R σ) ∧
  ∀ t : ℝ, targets E p r * Real.exp t ≤ N →
    ∀ _ : Fintype ↥L, (∑ x : ↥L, energy x.val) ≤ (total E H p b r:ℝ) * limitSq E p b H R t

theorem reach {V : Type} [Fintype V] (degree : Fintype.card V = Module.finrank ℤ (𝓞 E)) :
    (Fintype.card (V → Fin r → ZMod p) : ℝ) = targets E p r := by
  rw [target_size,ZMod.card,Nat.cast_pow,degree,targets]

theorem bounded_range {V : Type} [Fintype V] {N : ℕ}
    (degree : Fintype.card V = Module.finrank ℤ (𝓞 E))
    (hH : 0 < H) (R : ℝ)
    (f : (Fin b → Res E H) → Fin b → 𝓞 E)
    (u : (V → Fin r → ZMod p) → Fin b → 𝓞 E)
    (sf : ∀ w, box H (f w)) (su : ∀ y, radius (u y) R ∨ box p (u y))
    (su' : ∀ t : ℝ, targets E p r * Real.exp t ≤ N →
        (∑ y, energy (u y)) / targets E p r ≤ R^2 + Real.exp (-t)*boxCost E b p)
    (inj : Function.Injective (letter H f u)) :
    Bounds E H p b r N R (Set.range (letter H f u)) := by
  let e := Equiv.ofInjective (letter H f u) inj
  have card := index_card V degree H p b r
  refine ⟨(Nat.card_congr e).symm.trans card,?_,?_⟩
  · rintro x ⟨z,rfl⟩ i σ
    exact letter_norm p H R f u sf su z i σ
  · intro t ht inst
    have : Finite (Res E H) := Nat.finite_of_card_ne_zero (by
      change Ideal.absNorm (Ideal.span {(H : 𝓞 E)}) ≠ 0
      rw [Ideal.absNorm_span_natCast]
      exact (pow_pos hH _).ne')
    let _ := Fintype.ofFinite (Res E H)
    have he := letter_energy p H R t f u sf (by rw [reach degree];exact su' t ht)
    rw [← e.sum_comp (fun x => energy x.val),← card,Nat.card_eq_fintype_card]
    exact he

end
end Erdos366.BatchGate
