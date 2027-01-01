import UnfoldSourceExact

/-! Identify the cleared second-factor constants as exact preimages
in K. This also fixes the direction of the automorphism. -/
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open MeasureTheory Finset Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
variable {P S L : Type} [Fintype P] [Fintype S] [Fintype L]
  {n : ℕ} {x y c d : K} {T : Family K}

namespace Source

def pullback (v : PPlace K p.val) (σ : Fontaine.Branch p K) :=
  ((atBranch v).symm σ).symm

theorem pullback_eq (v : PPlace K p.val) (σ : Fontaine.Branch p K) (a : K) :
    σ (pullback v σ a) = atPlace p v a := by
  obtain ⟨g,rfl⟩ := (atBranch v).surjective σ
  rw [pullback,Equiv.symm_apply_apply]
  change atPlace p v (g (g.symm a)) = _
  rw [AlgEquiv.apply_symm_apply]

theorem recover {v : PPlace K p.val} {σ : Fontaine.Branch p K} {a : K} {m : ℕ}
    {z : 𝓞 K} (h : σ z = (m:ℂ_[p]) * atPlace p v a) :
    (z:K) = (m:K) * pullback v σ a := by
  apply σ.injective
  rw [h,map_mul,map_natCast,pullback_eq]

theorem Exact.branch {B : AtPrime p K (Module.finrank ℚ K) n}
    {v : PPlace K p.val} {t : Test p} (h : Exact B v t x y c d)
    (j : Fin B.count) (i : Fin 8) (b : Fin (Module.finrank ℚ K)) :
    let I := B.rows j
    let A := I.constants.A i b
    let t₀ : K := I.constants.t i b
    let m := inFlag t.f x y c d
    let u := pullback v (B.branches b)
    (A.a : K) = t₀ * u m.a ∧ (A.b : K) = t₀ * u m.b ∧
    (A.c : K) = t₀ * u m.c ∧ (A.d : K) = t₀ * u m.d := by
  obtain ⟨ha,hb,hc,hd⟩ := h.2.2 j i
  have S := (B.rows j).constants.spec i b
  exact ⟨recover (S.a.trans (congrArg (_ * ·) ha)), recover (S.b.trans (congrArg (_ * ·) hb)),
    recover (S.c.trans (congrArg (_ * ·) hc)), recover (S.d.trans (congrArg (_ * ·) hd))⟩

end Source

#print axioms Source.pullback_eq
#print axioms Source.recover
#print axioms Source.Exact.branch
end
end Global366.SlotEnergy
