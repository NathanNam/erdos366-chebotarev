import BJ78Match
import AZ78Pair


namespace Erdos366.BinaryGate
open Erdos366.VectorGate
open Erdos366.GuardShift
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

variable 
    {D : α → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Ξ : Ctx T D} {y : ∀ i, D i → ∀ j, F j i} [Finite κ]

omit [∀ n, Nonempty (A n)] in
theorem align_price (code : Codes g d readout) (hl : labels tag r) (ho : Ordered I r)
    (all : ∀ j, j ∈ q)
    (w : Aligned (warm T tag k d |(0:ℝ)| 0) I m
      (inputs φ (ports g) (fun _ => decode code)) r π Ξ y)
    {p : Asymptotic u} (hp : Quote T tag code I m φ r π q h s hs 0 p) :
    p = Erdos366.ReplaceGate.charge Ξ y h := by
  obtain ⟨Q,_,_,Λ,j,b,v,d',f,t,c,e⟩ := w
  have a := read_eq ho (recovered_inputs T code hl (le_refl |(0:ℝ)|) φ) hp f t
  have eq := coordinates T (X := F) (fun k i => π k i ∘ v i) q all h Λ (fun _ => id)
  rw [show heights h s 0 |(0:ℝ)| = fun _ => h by funext k; simp [heights]] at a
  have r' := c.inc (Raw.tap (fun _ => up h)) y
  have ev : (fun i w a => π a i (v i w)) = (fun i w => y i (d' i w)) :=
    funext fun i => funext fun w => funext (e i w)
  exact a.symm.trans (eq.trans ((congrArg (fun z => Erdos366.ReplaceGate.charge Λ z h) ev).trans r'))

end
end Erdos366.BinaryGate
