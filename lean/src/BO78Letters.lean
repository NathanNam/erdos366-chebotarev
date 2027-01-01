import BN78Finish

namespace Erdos366.RingGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
open scoped Classical
open Erdos366.AgreeGate
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}
open Erdos366.JointGate Erdos366.VectorGate Erdos366.RawPacket Erdos366.QuotientTerm
open Erdos366.BinaryGate Erdos366.DigitMotion 
open Erdos366.FreshGate (ambient)
variable {V β : Type} {F : V → Type} [∀ v, Field (F v)]
    {P : ∀ v, PlaceData (F v)} {n : V → ℕ} {d : β → V → ℕ}
variable [Fintype V] [Fintype β] [∀ v, Fintype (F v)]
    {tag : β → Sector} {s : Tree β Unit} {S : Shape} {J : Sector} {δ B h : ℝ}
open Erdos366.GuardShift

open Erdos366.TapPrice Erdos366.Projection
variable (A : AlphabetData P d)
    [∀ b, Fintype (A.letters b)] [∀ b, Nonempty (A.letters b)]

/-- At zero all digits on a leaf have one common sector and height. -/
theorem iso (T : Series u) (tag : β → Sector) :
    (letters T tag A.letters).Iso (motion T tag F d 0)
      (fun _ => Equiv.piCongrRight (reword A)) := by
  rw [base_motion]
  refine ⟨.of_forall fun _ J x y => ?_,.of_forall fun i => ?_⟩
  · constructor
    · intro e b h
      exact congrArg (reword A b) (funext fun v => funext fun j => e b v j h)
    · intro e b v j h
      exact congrFun (congrFun ((reword A b).injective
        (a₁ := x b) (a₂ := y b) (e b h)) v) j
  · simp only [letters,Ctx.base_b,Body.comap_tap]
    exact le_antisymm (Body.tap_mono _ _ fun _ _ e =>
      (Equiv.piCongrRight (reword A)).injective e)
      (Body.tap_mono _ _ fun _ _ e => congrArg (Equiv.piCongrRight (reword A)) e)

/-- The transformed leaf values themselves on fresh letters. -/
def values (n : V → ℕ) (b : β) (_ : α) (x : ∀ b, A.letters b) : Batch P n :=
  fun v => reduceAt (P v) (n v) (A.value b (x b) v)

omit [∀ b, Fintype (A.letters b)] [∀ b, Nonempty (A.letters b)] in
theorem source_eq (n : V → ℕ) :
    pull (values (α := α) A n) (fun _ => Equiv.piCongrRight (reword A)) =
      inputs (fun _ => table A n) (ports (basisCode F d))
        (fun _ => decode (alphabet F d)) := by
  funext b i x
  change fullWord A n ⟨b,x b⟩ = table A n
    (basisCode F d b (decode (alphabet F d) x b))
  rw [decoded,table_key]

def LetterPrice (T : Series u) (tag : β → Sector) (s : Tree β Unit)
    (n : V → ℕ) (h : ℝ) (p : Asymptotic u) :=
  ProjectedQuote (letters T tag A.letters) ambient (mult P n) (values A n) s
    (targets (fun _ => ∀ b, A.letters b)
      [tapTest T (rootSector s) (fun _ => AddMonoidHom.id (Batch P n)) (le_refl h)]) p

theorem letter_iff (T : Series u) (tag : β → Sector) (s : Tree β Unit)
    (n : V → ℕ) (h : ℝ) (p : Asymptotic u) :
    LetterPrice A T tag s n h p ↔ Whole T tag s A n h p := by
  unfold LetterPrice
  rw [← quote_iso (iso A T tag),source_eq]
  unfold ProjectedQuote Whole
  simp only [targets,joint,List.map_cons,List.map_nil,sendRequest,point,
    tapTest,sequential,add_zero,Erdos366.ReplaceGate.charge]
  rfl

theorem lower (T : Series u) (tag : β → Sector) (s : Tree β Unit)
    (n : V → ℕ) (h low : ℝ) (m : Lower T tag s A n h low) :
    (∃! p, LetterPrice A T tag s n h p) ∧
    ∀ p, LetterPrice A T tag s n h p → Asymptotic.const u low ≤ p := by
  simp only [letter_iff]
  exact m

open Erdos366.FreshGate
/- The two typeclass instances on the leaf alphabets need no further
hypothesis. Take them from the very same bijections. -/
omit [∀ b, Fintype (A.letters b)] [∀ b, Nonempty (A.letters b)] in
theorem from_comparison {G C : ℝ} (cmp : Comparison T S G C J)
    (hn : ∀ v, 0 < n v) (hb : 1 ≤ B) (top : ∀ v, (n v:ℝ) ≤ B)
    (lim : B ≤ (⌈Real.exp ((Real.log G)^2)⌉₊:ℝ) * G^C)
    (a : Aligned S (offset G) J n tag d s) (hh : 0 ≤ h)
    {b e w c : ℝ} (bp : 0 < b) (cp : 0 < c)
    (eq : size F n = b*e*w) (len : ∀ v, c*b ≤ n v) :
    letI : ∀ i, Fintype (A.letters i) := fun i => Fintype.ofEquiv _ (reword A i)
    letI : ∀ i, Nonempty (A.letters i) := fun i => ⟨reword A i 0⟩
    (∃! p, LetterPrice A T tag s n h p) ∧
    ∀ p, LetterPrice A T tag s n h p →
      Asymptotic.const u (b*J.mass*(h*e*w*
        (1-rate S (offset G) (c*b)-penalty (levels S) (offset G) B))) ≤ p := by
  let _ : ∀ i, Fintype (A.letters i) := fun i => Fintype.ofEquiv _ (reword A i)
  let _ : ∀ i, Nonempty (A.letters i) := fun i => ⟨reword A i 0⟩
  exact lower A T tag s n h _
    ((cmp V F n hn B hb top lim β tag d s a P A h hh).2 b e w c bp cp eq len)

end
end Erdos366.RingGate
