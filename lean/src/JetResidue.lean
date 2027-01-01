import JetNorm
import JetWalk
import JetRestrict

/-! Identify the size of the one extra quotient in the truncated target.
Its generator is the class of one, acted on through the slot map. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes} {F : Fontaine p} {S ι : Type} [CommRing S] {m : ℕ}
namespace Table
variable (B : Table F S ι m) [DecidableEq ι]

abbrev Layer (k : ι → ℕ) (i : ι) :=
  Trunc (B.pt i).ξ 1 ⧸ LinearMap.range (B.pivotMap k i)

theorem sized_layer (k : ι → ℕ) (i : ι) (h : IsLeast (B.values k i) (sInf (B.values k i))) :
    RSize F B.up (B.Layer k i)
      (B.discount i * (sInf (B.values k i) + ord p ((B.pt i).θ (B.den i)))) := by
  obtain ⟨z,hz,hz1,he,hn⟩ := B.norm_pivot k i h
  rw [← he]
  let _ : Module F.A (B.Layer k i) := Module.compHom _ B.up
  let q := (LinearMap.range (B.pivotMap k i)).mkQ
  let l := Jet.mk (B.pt i).ξ 1
  have action (a : F.A) : a • q (l 1) = q (l (B.up a)) := by
    change B.up a • q (l 1) = _
    rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
  refine sized_scaled F (B.Layer k i) (q (l 1)) (B.slot i) hz hz1 ?_ ?_
  · intro x
    obtain ⟨y,rfl⟩ := (LinearMap.range (B.pivotMap k i)).mkQ_surjective x
    obtain ⟨a,rfl⟩ := mk_surj (B.pt i).ξ 1 y
    refine ⟨F.br (B.slot i) ((B.pt i).θ a), F.br_mem .., ?_⟩
    rw [action]
    apply congrArg q
    rw [mk_eq_iff, B.restrict, F.br_spec _ ((B.pt i).small a)]
  · intro a _ _
    rw [action, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (hn (B.up a)).trans (by rw [B.restrict])

#print axioms sized_layer
end Table
end
end Global366.Jet
