import BI78Origin
import BI78Normal

namespace Erdos366.VectorGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.BaseChange Erdos366.Projection Erdos366.SharedEval
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.QuotientTerm Erdos366.TapPrice Erdos366.Literal
open Erdos366.DigitMotion Erdos366.RawPacket Erdos366.GuardShift
variable {α : Type} {u : Ultrafilter α} {T : Series u}

/-- The conditional deduction into the original field-list curve. Its
one comparison premise only asks for recovery on one evaluation. -/
def Transfer {Y : α → Type} [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {D : α → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    (Ξ : Ctx T D) (y : ∀ i, D i → Y i) (h R : ℝ) :=
  ∀ {β V ι δ κ : Type} [Fintype β] [Fintype V] [Fintype ι] [Finite κ]
    {A : β → Type} [∀ n, Fintype (A n)]
    {k : V → Type} [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)]
    {tag : β → Sector} {d : β → V → ℕ} {g : ∀ n, A n → Vec ι}
    {readout : ∀ n, Vec ι → Words k (d n)}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {F : κ → α → Type} [∀ j i, Finite (F j i)] [∀ j i, AddCommGroup (F j i)]
    {I : Sector} {r : Tree β δ} {m : δ → ∀ i, G i →+ G i →+ G i}
    {φ : ∀ i, Vec ι →+ G i} {π : ∀ j i, G i →+ F j i} {q : List κ}
    {s : κ → ℝ} (hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 1) (code : Codes g d readout),
    labels tag r → Ordered I r → (∀ j, j ∈ q) →
    Witness (warm T tag k d |(0:ℝ)| 0) I m
      (inputs φ (ports g) (fun _ => decode code)) r π Ξ y →
    Origin (Quote T tag code I m φ r π q h s hs) R

open Erdos366.ReplaceGate Erdos366.SiteGate
open Erdos366.FreshGate (ambient)
variable {V : Type} [Fintype V] {F : V → Type} [∀ v, Field (F v)] [∀ v, Finite (F v)]
    {J : Sector} {n : V → ℕ} {S : Shape} {d h : ℝ}
    {t : ∀ v, Layout ambient J (n v)}
    {z : ∀ v, Input T (F v) J (n v)}

theorem transfer (q₀ : Bounds S d z)
    (h m : ℝ) (hh : 0 ≤ h) (hm : 0 < m) (hn : ∀ v, m ≤ n v) :
    Transfer (product z) (combinedAt z) h
      (h * J.mass * (1-rate S d m) * size F n) := by
  obtain ⟨x,_,hx,lo,_⟩ := q₀ h m hh hm hn
  have lower := (Asymptotic.const_le (u := u)).mpr lo
  intro β V ι δ κ _ _ _ _ A _ k _ _ tag d g readout G _ _ F _ _ I r m φ π q s hs code hl ho all w
  exact field_origin (hs := hs) code hl ho all w (lower.trans hx.ge)

end
end Erdos366.VectorGate
