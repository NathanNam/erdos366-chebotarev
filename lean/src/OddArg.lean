import OddArgEven
namespace Odd366
set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation "EZ" => QuadraticAlgebra ℤ (-1) (-1)
open Finset
open scoped QuadraticAlgebra

/-- Exclusion in both orientations. The two hypotheses are the integral
    binomial estimates for a nonzero even coordinate. -/
theorem absurd_power
    (even_linear : ∀ {p : ℕ} {b : ℤ} {L : ℕ → ℤ}, Nat.Prime p → 5≤p → Even b →
      (∑ i ∈ range (p+1), (p.choose i : ℤ)*b^i*L i)=L 0 → Odd (L 1) → b=0)
    (even_quadratic : ∀ {p : ℕ} {b : ℤ} {L : ℕ → ℤ}, Nat.Prime p → 5≤p → Even b →
      (∑ i ∈ range (p+1), (p.choose i : ℤ)*b^i*L i)=L 0 → L 1=0 → Odd (L 2) → b=0)
    {p : ℕ} (hp : Nat.Prime p) (h5 : 5≤p) {k t : ℤ} (hk : 0<k) (ht : t=1 ∨ t=2)
    (z : EZ) (he : z^p = (⟨1+k*t,k⟩ : EZ)) : False := by
  obtain ⟨R,⟨hi,hs⟩,hl,hr,hw⟩ := slot_choose hp h5 ht
  obtain ⟨b,hb,hne,heq⟩ := slot_even hp h5 hk ht z he hi hs hr hw
  rcases hl with hl | ⟨hl,hq⟩
  · exact hne (even_linear (L:=fun i => slot t (R^i)) hp h5 hb heq (by simpa using hl))
  · exact hne (even_quadratic (L:=fun i => slot t (R^i)) hp h5 hb heq (by simpa using hl) hq)

end Odd366
#print axioms Odd366.absurd_power
