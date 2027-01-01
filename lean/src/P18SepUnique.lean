import P18SepPlaces
import P18SepLocal

/-! Independence of the p-prime denominator and resulting row lift. -/
namespace Erdos366.Layer
open NumberField Global366 OAI.NumberTheory.Beal.Jets Erdos366.Sep
open OAI.NumberTheory.Transcendence.Arith
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {E : Type} [Field E] {p : Nat.Primes}

theorem Represents.unique {x : E} {a b : (prism p).R E}
    (ha : Represents p x a) (hb : Represents p x b) : a = b := by
  obtain ⟨n,z,hn,hz,he⟩ := ha
  obtain ⟨m,w,hm,hw,hf⟩ := hb
  have eq : (m : 𝓞 E) * z = (n : 𝓞 E) * w := by
    apply RingOfIntegers.coe_injective
    rw [map_mul, map_mul, map_natCast, map_natCast]
    change (m : E) * (z : E) = (n : E) * (w : E)
    rw [← hz, ← hw, mul_left_comm]
  have h := congrArg ((prism p).const E) eq
  rw [map_mul, map_mul, map_natCast, map_natCast, ← he, ← hf, mul_left_comm] at h
  exact (denominator_unit p E hn).mul_left_cancel ((denominator_unit p E hm).mul_left_cancel
    (by rw [mul_left_comm, mul_left_comm (m : (prism p).R E) _ b]; exact h))

variable [NumberField E] {m : ℕ} {ι : Type}

theorem row_lift (p : Nat.Primes) (b : ι → Fin m → E)
    (hint : ∀ h j, ∀ v : FinPlace E, v.resPrime.val = p.val → v.abv (b h j) ≤ 1) :
    ∃! a : ι → Fin m → (prism p).R E, ∀ h j, Represents p (b h j) (a h j) := by
  choose a ha using fun h j => represents_at_places p (b h j) (hint h j)
  exact ⟨a, ha, fun c hc => funext fun h => funext fun j => (hc h j).unique (ha h j)⟩

end
end Erdos366.Layer
