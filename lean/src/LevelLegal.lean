import LevelAxis

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

/-- A nonconstant assignment can be confined to the positive side. -/
def oneSide (R : Ask K Z) : Prop := ∀ i : Port, i.1 = false → R.H i = R.L i

def absorb (R : Ask K Z) : Request K (2*Z) where
  h := R.H
  l := R.L
  b := fun _ => 0
  y := R.goal
  above := fun _ => Nat.zero_le _
  low i g := by unfold Ask.goal; split; exact R.ordered i; exact le_rfl
  high i g := by unfold Ask.goal; split; exact le_rfl; exact R.ordered i
  ordered := R.ordered
  bound i := (R.cap i).trans (by omega)

variable [IsGalois ℚ K]

theorem same_on_true (A : Station K M) {g d : Aut K} (hg : A.side g true)
    (hd : A.side d true) (rel : Exterior.Related g d) : g = d := by
  rcases rel with rfl | ⟨φ,rfl⟩
  · rfl
  have he : A.a * A.T.label (partner φ g) ≡ A.a * A.T.label g [MOD M] := hd.trans hg.symm
  have hcop : M.Coprime A.a := A.T.prime.coprime_iff_not_dvd.mpr
    (fun h => A.lt.not_ge (Nat.le_of_dvd A.pos h))
  exact False.elim (A.T.distinct φ g ((Nat.ModEq.cancel_left_of_coprime hcop he).eq_of_lt_of_lt
    (A.T.lt _) (A.T.lt _)))

theorem matched (A : Station K M) {R : Ask K Z} (h : oneSide R) : Exterior.Matched A R := by
  intro g d i w u v hi hw rel vi vw
  have only {b : Bool} (hv : R.varies b) : b = true := by
    obtain ⟨s,hs,hh⟩ := hv
    cases b
    · exact False.elim (hh.ne (h s hs).symm)
    · rfl
  have he := same_on_true A ((only vi) ▸ hi.1) ((only vw) ▸ hw.1) rel
  exact congrArg R.high he

theorem compatible (A : Station K M) {R : Ask K Z} (h : oneSide R) :
    Exterior.compatible A (absorb R) := by
  intro g d i w u v hi hw rel
  by_cases h1 : i.1 = false
  · exact Or.inl (h i h1)
  by_cases h2 : w.1 = false
  · exact Or.inr (Or.inl (h w h2))
  have a : i.1 = true := by cases e : i.1 <;> simp_all only [not_true_eq_false]
  have b : w.1 = true := by cases e : w.1 <;> simp_all only [not_true_eq_false]
  have he := same_on_true A (g:=g) (d:=d) (a ▸ hi.1) (b ▸ hw.1) rel
  subst d
  cases hg : R.high g <;> simp [Station.Aligned,absorb,Ask.goal,hg]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms same_on_true
#print axioms matched
#print axioms compatible
