import AZ78Guard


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

/-- s is the slope used by SharedEval.Point. In the original frame the slope is s−1. -/
def heights (h : ℝ) (s : κ → ℝ) (x M : ℝ) (j : κ) := h + (s j - 1)*x + M

theorem heights_le (h : ℝ) (hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 1) (x M : ℝ) :
    ∀ j, heights h s x M j ≤ h + |x| + M := by
  intro j
  unfold heights
  apply add_le_add_left
  apply add_le_add_right
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [(hs j).1], by linarith [(hs j).2]⟩)

/-- Use the smallest shift dominating the absolute gradient. -/
def Quote (T : Series u) (tag : β → Sector) (code : Codes g d readout)
    (I : Sector) (m : δ → ∀ i, G i →+ G i →+ G i) (φ : ∀ i, Vec ι →+ G i)
    (r : Tree β δ) (π : ∀ j i, G i →+ F j i) (q : List κ) (h : ℝ) (s : κ → ℝ)
    (hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 1) (x : ℝ) (p : Asymptotic u) :=
  Reads (warm T tag k d |x| x) I m (inputs φ (ports g) (fun _ => decode code))
    r π q (heights h s x |x|) (heights_le h hs x |x|) p

omit [∀ n, Nonempty (A n)] in
theorem quote_iff (hl : labels tag r) (ho : Ordered I r)
    {co : α → ℝ} (hd : Tendsto co (u : Filter α) atTop) {x M : ℝ} (hx : |x| ≤ M) :
    Quote T tag code I m φ r π q h s hs x p₀ ↔
    Reads (warm T tag k d M x) I m (inputs φ (ports g) (fun _ => decode code))
      r π q (heights h s x M) (heights_le h hs x M) p₀ :=
  guard_iff code hl ho hd le_rfl hx (fun j => by simp [heights])

omit [∀ n, Nonempty (A n)] in
theorem quote_point (hl : labels tag r) (ho : Ordered I r)
    {co : α → ℝ} (hd : Tendsto co (u : Filter α) atTop) {x : ℝ} (hx : 0 ≤ x) :
    Quote T tag code I m φ r π q h s hs x p₀ ↔
    Point T tag code I m φ r π q h s (fun j => (hs j).2) x hx p₀ :=
  guard_iff code hl ho hd le_rfl (abs_of_nonneg hx).le (fun j => by unfold heights pitch; ring)

end
end Erdos366.GuardShift
