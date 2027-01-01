import U18ScalarPrior

namespace Erdos366.Fibres
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Global366 Global366.Jet Erdos366.Layer
open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
variable {ι : Type} {r m : ℕ}

abbrev Fibre (pos : ι → Fin m) (a : Fin m) := {j // pos j = a}

def part {T : Type} (pos : ι → Fin m) (f : ι → T) (a : Fin m) :
    Fibre pos a → T := fun j => f j.val

def centre (pos : ι → Fin m) (i : ι) : Fibre pos (pos i) := ⟨i,rfl⟩

/-- The image consists exactly of the functions constant on each fibre. -/
structure ExactInputs {S : Type} [CommRing S] (pos : ι → Fin m)
    (L : Col S r →ₗ[S] (ι → S)) : Prop where
  same : ∀ i j, pos i = pos j → ∀ z, L z i = L z j
  full : ∀ t : Fin m → S, ∃ z, ∀ j, L z j = t (pos j)

variable (τ : ι → Layer.Slot p E) (pos : ι → Fin m)
    (L : Col ((prism p).R E) r →ₗ[(prism p).R E] (ι → (prism p).R E))

theorem restrict_readings (h : ExactInputs pos L) (k : ι → ℕ) (i : ι) :
    readings (parameter τ) (direction τ) L k i =
      readings (parameter (part pos τ (pos i))) (direction (part pos τ (pos i)))
        (Layer.single p E _) (part pos k (pos i)) (centre pos i) := by
  ext a
  constructor
  · rintro ⟨c,b,hc,hb,ha⟩
    refine ⟨fun _ => L c i,b,?_,hb,ha⟩
    rw [req_zero] at hc ⊢
    intro j
    change parameter τ j.val ^ k j.val ∣ L c i
    rw [← h.same j.val i j.property c]
    exact hc j.val
  · rintro ⟨c,b,hc,hb,ha⟩
    obtain ⟨z,hz⟩ := h.full (fun a => if a = pos i then c 0 else 0)
    refine ⟨z,b,?_,?_,ha⟩
    · rw [req_zero] at hc ⊢
      intro j
      rw [hz]
      by_cases hj : pos j = pos i
      · rw [ite_eq_left hj]
        exact hc ⟨j,hj⟩
      · rw [ite_eq_right hj]
        exact dvd_zero _
    · rw [hz,ite_eq_left rfl]
      exact hb

end
end Erdos366.Fibres
