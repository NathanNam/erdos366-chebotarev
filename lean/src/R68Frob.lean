import R68Witt

namespace Erdos366.Rho
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Beal.Profile
open MvPolynomial
variable {p n l : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

/-- Truncated Witt Frobenius on an arbitrary coefficient ring. -/
def step (p n : ℕ) [Fact p.Prime] (R : Type) [CommRing R] :
    W p (n+1) R →+* W p n R :=
  W.ofDesc (fun x => W.ofFull (WittVector.frobenius (W.ofFull_surjective x).choose))
    (W.ofFull.comp WittVector.frobenius) (by
      intro x
      apply W.ext
      intro j
      apply frob_dep
      intro i hi
      exact congrArg (fun w : W p (n+1) R => w.slot ⟨i,by omega⟩)
        (W.ofFull_surjective (s := n+1) (W.ofFull x)).choose_spec)

theorem step_full (x : WittVector p R) :
    step p n R (W.ofFull x) = W.ofFull (WittVector.frobenius x) := by
  apply W.ext
  intro j
  apply frob_dep
  intro i hi
  exact congrArg (fun w : W p (n+1) R => w.slot ⟨i,by omega⟩)
    (W.ofFull_surjective (s := n+1) (W.ofFull x)).choose_spec

theorem step_teich (x : R) :
    step p n R (W.teich x) = W.teich (x^p) := by
  exact (step_full (WittVector.teichmuller p x)).trans (congrArg W.ofFull (on_teich x))

theorem step_map (φ : R →+* S) (x : W p (n+1) R) :
    W.map φ (step p n R x) = step p n S (W.map φ x) := by
  obtain ⟨u,rfl⟩ := W.ofFull_surjective x
  rw [step_full]
  change W.ofFull (WittVector.map φ (WittVector.frobenius u)) =
      step p n S (W.ofFull (WittVector.map φ u))
  rw [frob_natural,step_full]

theorem step_red (hp : (p : R) = 0) (x : W p (n+1) R) (i : Fin n) :
    (step p n R x).slot i = (x.slot (Fin.castLE (Nat.le_succ n) i))^p := by
  obtain ⟨u,rfl⟩ := W.ofFull_surjective x
  rw [step_full,W.slot_ofFull,W.slot_ofFull,WittVector.coeff_frobenius,
    WittVector.frobeniusPoly,map_add,map_pow,aeval_X,map_mul,aeval_C]
  simp [hp]

end
end Erdos366.Rho
