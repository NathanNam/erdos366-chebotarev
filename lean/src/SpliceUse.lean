import SpliceRun

/-! Convert the certificate to the project's actual graded-space
condition and the unscaled active minor on the physical packet rows. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
open Interlace GainLink.Packet
set_option maxHeartbeats 5000000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}

variable {A : Net K Z n}

omit [NumberField K] in
private theorem one_eq {T : Type} (d e : DecidableEq T) :
    @One.one (Matrix T T K) (@Matrix.one T K d _ _) =
    @One.one (Matrix T T K) (@Matrix.one T K e _ _) := by
  rw [Subsingleton.elim d e]

theorem monomial_lift (S : Type) [DecidableEq S] (n : ℕ) (x y c d : K) (g : Aut K) :
    liftBasis S (mono n x y c d g) = monomials S n x y c d g := by
  unfold liftBasis mono monomials
  exact congrArg (fun E : Matrix S S K => Matrix.fromBlocks
    (SymStep.powerMatrix n (g.symm x) (g.symm y) (g.symm c) (g.symm d)) 0 0 E)
    (one_eq _ _)

theorem rank_eq (S : Type) (n : ℕ) (r : Option S → ℕ) :
    blockRank (Fin (n+1)) r = priorities n r := by
  funext i
  cases i <;> rfl

namespace Net
def incoming (A : Net K Z n) (p : Z → Spec) (z : Z) :=
  Sum.elim (start p n z) (A.src z)
def outgoing (A : Net K Z n) (v : State Z n) (z : Z) :=
  Sum.elim (v z) (A.dst z)

theorem Valid.guide (h : A.Valid p cl x y c d v) (z : Z) (σ : K →+* ℂ) :
    Nonempty (Guide (reading A.X x y c d (cl z)) (A.incoming p z)
      (A.outgoing v z) (priorities n A.r) σ) := by
  have hh := h.2 z σ
  rw [monomial_lift,rank_eq] at hh
  exact hh

theorem Valid.grades (h : A.Valid p cl x y c d v) (hd : x*d-y*c=1) (z : Z) (σ : K →+* ℂ) :
    (∀ k, LinearIndependent K (atLevel (A.incoming p z) A.X.row k)) ∧
    Adapted (priorities n A.r) A.X.row (A.incoming p z)
      (monomials A.S n x y c d (cl z)).row (A.outgoing v z) := by
  obtain ⟨D⟩ := h.guide z σ
  let _ : LinearOrder (Coord n A.S) := Guide.rankOrder (priorities n A.r)
  refine ⟨D.asCert.packet_free hd,D.asCert.packet_adapted hd ?_⟩
  intro i j hij
  refine (D.lead i j hij).trans ?_
  by_cases hi : i=j <;> simp [hi]

theorem Valid.volume (h : A.Valid p cl x y c d v) (z : Z) (σ : K →+* ℂ) (k : ℕ) :
    Nonempty (Active (A.outgoing v z) k ≃ Active (A.incoming p z) k) ∧
    ∀ e : Active (A.outgoing v z) k ≃ Active (A.incoming p z) k,
      Built ((Component.minor (atLevel (A.incoming p z) A.X.row k) e
        (fun j => readAt x y c d (cl z) j.val)).map σ) := by
  obtain ⟨D⟩ := h.guide z σ
  exact ⟨⟨D.activeEquiv k⟩,D.minor k⟩

end Net
end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms Net.Valid.guide
#print axioms Net.Valid.grades
#print axioms Net.Valid.volume
