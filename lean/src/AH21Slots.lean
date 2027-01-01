import AH21Lift
import AH21Once

namespace Erdos366.GraphLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open scoped Classical
open Erdos366.Flag
open Erdos366.BlockFlag Erdos366.Layer
variable {p : Nat.Primes} {E ι : Type} [Field E] {m k r : ℕ} (π : Layout m k r)
  (τ : ι → Layer.Slot p E) (q : ι → ℕ) (x : ι → Fin m → E) (b c : ι → Fin k → E)

def synchronized (z : ι → Fin m → E) : Prop :=
  ∀ t, Applies (rowsAt τ t x) (rowsAt τ t b) (rowsAt τ t c) (rowsAt τ t z)

theorem synchronize (h : filtered τ q b c) :
    ∃! z, synchronized τ x b c z := by
  choose z hz using fun t => (unique_earlier (localQ τ t q) (rowsAt τ t x)
    (rowsAt τ t b) (rowsAt τ t c) (h t)).exists
  let w : ι → Fin m → E := fun i => z (τ i) ⟨i,rfl⟩
  have hw (t : Layer.Slot p E) : rowsAt τ t w = z t := by
    funext i
    obtain ⟨j,rfl⟩ := i
    rfl
  refine ⟨w,fun t => ?_,?_⟩
  · rw [hw]
    exact hz t
  intro u hu
  funext i
  have he := (unique_earlier (localQ τ (τ i) q) (rowsAt τ (τ i) x)
    (rowsAt τ (τ i) b) (rowsAt τ (τ i) c) (h (τ i))).unique (hu (τ i)) (hz (τ i))
  exact congrFun he ⟨i,rfl⟩

variable [Fintype ι] (z : ι → Fin m → E)

theorem synchronized_levels (h : filtered τ q b c) (a : synchronized τ x b c z) :
    filtered τ q (together π x b) (together π z c) ∧
    ∀ t l, Flag.change E (localQ τ t q) l (rowsAt τ t (together π x b))
      (rowsAt τ t (together π z c)) = Flag.change E (localQ τ t q) l
        (rowsAt τ t b) (rowsAt τ t c) := by
  have aux (t : Layer.Slot p E) :=
    lifted_levels π (localQ τ t q) (rowsAt τ t x) (rowsAt τ t b) (rowsAt τ t c)
      (rowsAt τ t z) (h t) (a t)
  exact ⟨fun t => (aux t).1,fun t => (aux t).2⟩

theorem synchronized_factor (h : filtered τ q b c) (a : synchronized τ x b c z)
    (t : Layer.Slot p E) :
    factorAt τ q (together π x b) (together π z c) t = factorAt τ q b c t :=
  lifted_product π (localQ τ t q) (rowsAt τ t x) (rowsAt τ t b) (rowsAt τ t c)
    (rowsAt τ t z) (h t) (a t)

end
end Erdos366.GraphLift
