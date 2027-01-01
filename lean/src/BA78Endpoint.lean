import BA78Plan


namespace Erdos366.MatchCarry
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection
open Erdos366.SharedEval
open Erdos366.GuardShift

variable {α β V : Type} {u : Ultrafilter α} {T : Series u}
    [Fintype β] [Fintype V] {A : β → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    {k : V → Type} [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)]
    {tag : β → Sector} {d : β → V → ℕ}
variable {ι : Type} {g : ∀ n, A n → Vec ι}
    {readout : ∀ n, Vec ι → Words k (d n)}
variable {t : ℝ} [Fintype ι]
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {δ : Type} {I : Sector} {r : Tree β δ}
    {m : δ → ∀ i, G i →+ G i →+ G i}
variable {φ : ∀ i, Vec ι →+ G i}
variable {κ : Type} {F : κ → α → Type}
    [∀ j i, Finite (F j i)] [∀ j i, AddCommGroup (F j i)]
    {π : ∀ j i, G i →+ F j i} {q : List κ}
    {a b c : κ → ℝ} {h₀ h₁ hm : ℝ}
    {ha : ∀ j, a j ≤ h₀} {hb : ∀ j, b j ≤ h₁} {hc : ∀ j, c j ≤ hm}
    {p₀ p₁ pm : Asymptotic u}
variable {h : ℝ} {s : κ → ℝ} {hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 1}
    {code : Codes g d readout}
variable {ι' δ' : Type} [Fintype ι'] {g' : ∀ n, A n → Vec ι'}
    {readout' : ∀ n, Vec ι' → Words k (d n)}
    {r' : Tree β δ'} {G' : α → Type} [∀ i, Finite (G' i)] [∀ i, AddCommGroup (G' i)]
    {U' : κ → α → Type} [∀ j i, Finite (U' j i)] [∀ j i, AddCommGroup (U' j i)]
variable {code' : Codes g' d readout'} {m' : δ' → ∀ i, G' i →+ G' i →+ G' i}
    {φ' : ∀ i, Vec ι' →+ G' i} {π' : ∀ j i, G' i →+ U' j i}

/- The two trees have a common stable evaluation before imposing the
arithmetic data on their outputs. -/
omit [∀ n, Nonempty (A n)] in
theorem joint_digits (T : Series u) (code : Codes g d readout)
    (hl : labels tag r) (ho : Ordered I r) {co : α → ℝ} (hd : Tendsto co (u : Filter α) atTop)
    (m : δ → ∀ i, G i →+ G i →+ G i) (φ : ∀ i, Vec ι →+ G i)
    (code' : Codes g' d readout') (hl' : labels tag r') (ho' : Ordered I r')
    (m' : δ' → ∀ i, G' i →+ G' i →+ G' i) (φ' : ∀ i, Vec ι' →+ G' i) (x : ℝ) :
    ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Λ : Ctx T Q) (j : ∀ i, Q i → (∀ n, Words k (d n))) (b : Asymptotic u)
      (v : ∀ i, Q i → G i) (w : ∀ i, Q i → G' i),
      Together (warm T tag k d |x| x) I m (inputs φ (ports g) (fun _ => decode code)) r
        m' (inputs φ' (ports g') (fun _ => decode code')) r' Λ j b v w :=
  joint_exists hd ho ho' (recovered_inputs T code hl (le_refl |x|) φ)
    (recovered_inputs T code' hl' (le_refl |x|) φ') m m'

omit [Fintype ι'] [∀ n, Nonempty (A n)] in
theorem matches_of_pieces (hl : labels tag r) (ho : Ordered I r) {Z : ℝ} (hz : 0 ≤ Z)
    (plans : ∀ x, (x = Z ∨ x = 2*Z) →
      Plan (warm T tag k d |x| x) I m (inputs φ (ports g) (fun _ => decode code)) r π
        m' (inputs φ' (ports g') (fun _ => decode code')) r' π' q h s Z x)
    (hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 1) :
    Matches (Quote T tag code I m φ r π q h s hs)
      (Quote T tag code' I m' φ' r' π' q h s hs) Z := by
  intro x p hx first
  have hx' : Z ≤ x := by rcases hx with rfl | rfl <;> linarith
  exact plan_reads (hs := hs) ho (recovered_inputs T code hl (le_refl |x|) φ) hz hx' (plans x hx) first

end
end Erdos366.MatchCarry
