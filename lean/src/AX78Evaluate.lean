import AX78Warm
import AX78Quote


namespace Erdos366.DigitMotion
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

variable {α β V : Type} {u : Ultrafilter α} {T : Series u}
    [Fintype β] [Fintype V] {A : β → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    {k : V → Type} [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)]
    {tag : β → Sector} {d : β → V → ℕ}
variable {ι : Type} {g : ∀ n, A n → Vec ι}
    {readout : ∀ n, Vec ι → Words k (d n)}
open Erdos366.Projection
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {I J : Sector} {h : ℝ}
variable {δ : Type} {t : Tree β δ}

theorem origin_quote (T : Series u) (tag : β → Sector) (hc : Codes g d readout)
    (φ : ∀ i, Vec ι →+ G i) (I : Sector) (m : δ → ∀ i, G i →+ G i →+ G i)
    (t : Tree β δ) (q : List (Test T G (rootSector t) h)) (r : Asymptotic u) :
    ProjectedQuote (motion T tag k d 0) I m
      (inputs φ (ports g) (fun _ => decode hc)) t
      (targets (fun _ => ∀ n, Words k (d n)) q) r ↔
    ProjectedQuote (letters T tag A) I m
      (inputs φ (ports g) (fun _ => id)) t
      (targets (fun _ => ∀ n, A n) q) r :=
  quote_iso (zero_iso T tag hc) (z := inputs φ (ports g) (fun _ => id))

omit [∀ n, Nonempty (A n)] in
theorem warm_quote [Fintype ι] (T : Series u) (hc : Codes g d readout)
    (hl : labels tag t) (ht : Ordered I t) {z M : ℝ} (hz : |z| ≤ M)
    (φ : ∀ i, Vec ι →+ G i) (m : δ → ∀ i, G i →+ G i →+ G i)
    {c : α → ℝ} (hco : Tendsto c (u : Filter α) atTop)
    (q : Schedule T (fun _ => ∀ n, Words k (d n)) G (rootSector t) h) :
    ∃! r, ProjectedQuote (warm T tag k d M z) I m
      (inputs φ (ports g) (fun _ => decode hc)) t q r :=
  projection_price hco ht (recovered_inputs T hc hl hz φ) m q

end
end Erdos366.DigitMotion
