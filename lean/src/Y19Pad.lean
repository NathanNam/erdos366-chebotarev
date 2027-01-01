import X19LiteralEnd

namespace Erdos366.Bands
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Global366 Global366.Jet Global366.Jet.L63 OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.Layer Erdos366.Diagonal

abbrev larger (m : ℕ) (ι : Type) [Fintype ι] := Fintype.card (Fin m ⊕ ι)

variable {ι : Type} [Fintype ι] {m : ℕ} {R : Type}

def joinVec (u : Fin m → R) (v : ι → R) : Fin (larger m ι) → R :=
  fun j => Sum.elim u v ((Fintype.equivFin (Fin m ⊕ ι)).symm j)

variable [DecidableEq ι] [CommRing R]

/-- Append an identity block indexed by the labelled occurrences. -/
def padRows (P : ℕ) (a : ι → Fin m → R) (i : ι) :=
  joinVec (fun j => (P : R)*a i j) (fun k : ι => if i=k then 1 else 0)

theorem pad_apply (P : ℕ) (a : ι → Fin m → R) (u : Fin m → R) (v : ι → R) :
    rowMap (padRows P a) (joinVec u v) = (P : R) • rowMap a u + v := by
  funext i
  change (∑ j, padRows P a i j * joinVec u v j) = (P : R)*(∑ j, a i j * u j) + v i
  rw [← Equiv.sum_comp (Fintype.equivFin (Fin m ⊕ ι)), Fintype.sum_sum_type]
  simp [padRows,joinVec, Finset.mul_sum, mul_assoc]

variable {E : Type} [Field E] {p : Nat.Primes}

theorem pad_independent (τ : ι → Layer.Slot p E) (P : ℕ) (a : ι → Fin m → E) :
    Independent τ (padRows P a) := by
  have h : LinearIndependent E (padRows P a) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
    simpa [Finset.sum_apply,padRows,joinVec] using
      congrFun hg ((Fintype.equivFin (Fin m ⊕ ι)) (Sum.inr i))
  exact fun _ => h.comp _ Subtype.val_injective

theorem pad_repr [NumberField E] (p : Nat.Primes) (P : ℕ) (a : ι → Fin m → 𝓞 E) (i : ι)
    (k : Fin (larger m ι)) :
    Represents p (padRows P (fun i j => (a i j : E)) i k) (padRows P (rowsOver p a) i k) := by
  refine ⟨1,padRows P a i k,by simp,?_,?_⟩
  · unfold padRows joinVec
    cases (Fintype.equivFin (Fin m ⊕ ι)).symm k <;> simp
  · unfold padRows joinVec
    cases (Fintype.equivFin (Fin m ⊕ ι)).symm k <;> simp [rowsOver]

end
end Erdos366.Bands
