import BI78Link
import AZ78Pair


namespace Erdos366.VectorGate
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

/-- A single priced target to be recovered. One common stable evaluation
suffices because all quoted readings have the same joint increment. -/
def Witness {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] (Γ : Ctx T P) (I : Sector)
    (m : δ → ∀ i, G i →+ G i →+ G i)
    (z : β → ∀ i, P i → G i) (r : Tree β δ) (π : ∀ j i, G i →+ F j i)
    {Y : α → Type} [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {D : α → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    (Ξ : Ctx T D) (y : ∀ i, D i → Y i) :=
  ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
    (Λ : Ctx T Q) (j : ∀ i, Q i → P i) (b : Asymptotic u) (v : ∀ i, Q i → G i),
    FreePath Γ Λ j b ∧ Stable Λ I m (pull z j) r v ∧
      Covers Λ (fun i w a => π a i (v i w)) Ξ y

variable {Y : α → Type} [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {D : α → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Ξ : Ctx T D} {y : ∀ i, D i → Y i} [Finite κ]

omit [∀ n, Nonempty (A n)] in
theorem field_origin (code : Codes g d readout) (hl : labels tag r) (ho : Ordered I r)
    (all : ∀ j, j ∈ q)
    (w : Witness (warm T tag k d |(0:ℝ)| 0) I m
      (inputs φ (ports g) (fun _ => decode code)) r π Ξ y)
    {R : ℝ} (lo : Asymptotic.const u R ≤ Erdos366.ReplaceGate.charge Ξ y h) :
    Origin (Quote T tag code I m φ r π q h s hs) R := by
  intro p hp
  obtain ⟨Q,_,_,Λ,j,b,v,f,t,c⟩ := w
  have a := read_eq ho (recovered_inputs T code hl (le_refl |(0:ℝ)|) φ) hp f t
  have e : heights h s 0 |(0:ℝ)| = fun _ => h := by funext k; simp [heights]
  rw [e] at a
  have eq := coordinates T (X := F) (fun k i => π k i ∘ v i) q all h Λ (fun _ => id)
  exact (lo.trans (c.le h)).trans (eq.symm.trans a).le

end
end Erdos366.VectorGate
