import ReflectPrime

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace Reflection

def along (M : ℕ) (p : Nat.Primes) (r : ℕ) (x y : ℕ → ℝ) : ℝ :=
  if p.val = M then avg M x * avg M y else
    avg M (fun a => y (p.val^r * a % M) * x a)

def kernel (M : ℕ) (p : Nat.Primes) (δ : ℝ) (x y : ℝ → ℕ → ℝ) (r : ℕ) (w : ℝ) : ℝ :=
  if r = 0 then
    let c := avg M (fun a => x w a * y w a)
    δ*c - if p.val = M then c - avg M (x w) * avg M (y w) else 0
  else
    along M p r (x w) (y ((p.val:ℝ)^r*w)) + along M p r (y w) (x ((p.val:ℝ)^r*w))

end Reflection

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.kernel
