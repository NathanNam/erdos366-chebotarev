import R68Frob

namespace Erdos366.Rho
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Beal.Profile
open MvPolynomial
variable {p n l : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

variable {N d : ℕ}

/-- A uniform change of length and root index, including the
weighted scaling law before reduction modulo p. -/
structure Down (p n N d : ℕ) [Fact p.Prime] where
  le : n ≤ N
  r (R : Type) [CommRing R] : W p N R →+* W p n R
  natural {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : W p N R) :
    W.map φ (r R x) = r S (W.map φ x)
  teich {R : Type} [CommRing R] (x : R) :
    r R (W.teich x) = W.teich (x^(p^d))
  red {R : Type} [CommRing R] (hp : (p : R) = 0) (x : W p N R) (i : Fin n) :
    (r R x).slot i = (x.slot (Fin.castLE le i))^(p^d)

def Down.op (ρ : Down p n N d) :
    Shape.Unary 1 (p^d) (W.shape p N) (W.shape p n) where
  f := (ρ.r _).toAddMonoidHom
  map_f := ρ.natural
  f_scale c x := by
    change ρ.r _ (W.teich (c^1) * x) = W.teich (c^(p^d)) * ρ.r _ x
    rw [map_mul,pow_one,ρ.teich]

def Down.trunc (p : ℕ) [Fact p.Prime] (h : n ≤ N) : Down p n N 0 where
  le := h
  r _ := W.trunc h
  natural _ _ := rfl
  teich x := by simp
  red hp x i := by simp

def Down.more (ρ : Down p n N d) : Down p n (N+1) (d+1) where
  le := ρ.le.trans (Nat.le_succ _)
  r R := (ρ.r R).comp (step p N R)
  natural φ x := by rw [RingHom.comp_apply,ρ.natural,step_map,RingHom.comp_apply]
  teich x := by rw [RingHom.comp_apply,step_teich,ρ.teich,← pow_mul,← pow_succ']
  red hp x i := by
    rw [RingHom.comp_apply,ρ.red hp,step_red hp,← pow_mul,← pow_succ']
    rfl

def down (p n N d : ℕ) [Fact p.Prime] (h : n+d ≤ N) : Down p n N d := by
  induction d generalizing N with
  | zero => exact Down.trunc p h
  | succ d ih =>
    cases N with
    | zero => omega
    | succ N => exact (ih N (by omega)).more

end
end Erdos366.Rho
