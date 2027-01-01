import AZ78Prices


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

theorem warm_shift (T : Series u) (tag : β → Sector) (k : V → Type)
    [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)] (d : β → V → ℕ) (x M N : ℝ) :
    warm T tag k d N x = (warm T tag k d M x).shift (rise (N-M)) := by
  unfold warm
  rw [Ctx.shift_shift]
  have e : (fun _ : α => up M) + rise (N-M) = fun _ => up N := by
    funext i
    change up M + up (N-M) = up N
    rw [← up_add,add_sub_cancel]
  rw [e]

omit [∀ n, Nonempty (A n)] in
theorem guard_up (code : Codes g d readout) (hl : labels tag r) (ho : Ordered I r)
    {co : α → ℝ} (hd : Tendsto co (u : Filter α) atTop) {x M N : ℝ}
    (hx : |x| ≤ M) (hm : M ≤ N) (he : ∀ j, b j = a j + (N-M)) :
    Reads (warm T tag k d M x) I m (inputs φ (ports g) (fun _ => decode code))
      r π q a ha p₀ ↔
    Reads (warm T tag k d N x) I m (inputs φ (ports g) (fun _ => decode code))
      r π q b hb p₀ := by
  rw [warm_shift T tag k d x M N]
  exact reads_up hd ho (recovered_inputs T code hl hx φ) (sub_nonneg.mpr hm) (funext he)

omit [∀ n, Nonempty (A n)] in
theorem guard_iff (code : Codes g d readout) (hl : labels tag r) (ho : Ordered I r)
    {co : α → ℝ} (hd : Tendsto co (u : Filter α) atTop) {x M N : ℝ}
    (hx : |x| ≤ M) (hy : |x| ≤ N) (he : ∀ j, a j - M = b j - N) :
    Reads (warm T tag k d M x) I m (inputs φ (ports g) (fun _ => decode code))
      r π q a ha p₀ ↔
    Reads (warm T tag k d N x) I m (inputs φ (ports g) (fun _ => decode code))
      r π q b hb p₀ := by
  rcases le_total M N with h | h
  · exact guard_up code hl ho hd hx h (fun j => by linarith only [he j])
  · exact (guard_up code hl ho hd hy h (fun j => by linarith only [he j])).symm

end
end Erdos366.GuardShift
