import AZ78All
import AZ78Return


namespace Erdos366.GuardShift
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
variable {ι' δ' κ' : Type} [Fintype ι'] {g' : ∀ n, A n → Vec ι'}
    {readout' : ∀ n, Vec ι' → Words k (d n)}
    {r' : Tree β δ'} {G' : α → Type} [∀ i, Finite (G' i)] [∀ i, AddCommGroup (G' i)]
    {U' : κ' → α → Type} [∀ j i, Finite (U' j i)] [∀ j i, AddCommGroup (U' j i)]
    {s' : κ' → ℝ}

/-- A return to the unshifted product list. Both trees use the same
digit alphabets, lengths, labels and letters, with independent codes. -/
theorem quote_return (code : Codes g d readout)
    (hl : labels tag r) (ho : Ordered I r) {co : α → ℝ} (hd : Tendsto co (u : Filter α) atTop)
    (m : δ → ∀ i, G i →+ G i →+ G i) (φ : ∀ i, Vec ι →+ G i)
    (π : ∀ j i, G i →+ F j i) (q : List κ) (h : ℝ) (hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 1)
    (code' : Codes g' d readout') (hl' : labels tag r') (ho' : Ordered I r')
    (m' : δ' → ∀ i, G' i →+ G' i →+ G' i) (φ' : ∀ i, Vec ι' →+ G' i)
    (π' : ∀ j i, G' i →+ U' j i) (q' : List κ') (hs' : ∀ j, s' j ∈ Set.Icc (0:ℝ) 1)
    {Z R M L : ℝ} (hz : 0 ≤ Z) (hL : 0 ≤ L)
    (same : Matches (Quote T tag code I m φ r π q h s hs)
      (Quote T tag code' I m' φ' r' π' q' h s' hs') Z)
    (growth : Growth (Quote T tag code' I m' φ' r' π' q' h s' hs') M L)
    (base : Origin (Quote T tag code' I m' φ' r' π' q' h s' hs') R) :
    ∃ p, Reads (motion T tag k d 0) I m (inputs φ (ports g) (fun _ => decode code))
      r π q (fun _ => h) (fun _ => le_refl h) p ∧ Asymptotic.const u (R-2*L*Z) ≤ p := by
  have a := quote_curve T code hl ho hd m φ π q h hs
  have b := quote_curve T code' hl' ho' hd m' φ' π' q' h hs'
  obtain ⟨p,hp,_⟩ := a.1 0
  have w := (quote_point hl ho hd le_rfl).mp hp
  exact ⟨p,point_zero w,return_bound a b hz same growth hL base p hp⟩

end
end Erdos366.GuardShift
