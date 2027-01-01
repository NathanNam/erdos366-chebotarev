import AY78Motion


namespace Erdos366.SharedEval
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

def pitch (h : ℝ) (s : κ → ℝ) (Z : ℝ) (j : κ) := h + s j * Z

theorem pitch_le {s : κ → ℝ} (hs : ∀ j, s j ≤ 1) (h : ℝ) {Z : ℝ} (hz : 0 ≤ Z) :
    ∀ j, pitch h s Z j ≤ h + Z := fun j =>
  add_le_add le_rfl (mul_le_of_le_one_left hz (hs j))

/-- The guarding shift and the gradient move together. -/
def Point (T : Series u) (tag : β → Sector) (code : Codes g d readout)
    (I : Sector) (m : δ → ∀ i, G i →+ G i →+ G i) (φ : ∀ i, Vec ι →+ G i)
    (r : Tree β δ) (π : ∀ j i, G i →+ F j i) (q : List κ) (h : ℝ) (s : κ → ℝ)
    (hs : ∀ j, s j ≤ 1) (Z : ℝ) (hz : 0 ≤ Z) (p : Asymptotic u) :=
  Reads (warm T tag k d Z Z) I m (inputs φ (ports g) (fun _ => decode code))
    r π q (pitch h s Z) (pitch_le hs h hz) p

variable {s : κ → ℝ} {h Z : ℝ} {code : Codes g d readout} {hs : ∀ j, s j ≤ 1}

omit [∀ n, Nonempty (A n)] in
theorem point_exists (T : Series u) (code : Codes g d readout)
    (hl : labels tag r) (ho : Ordered I r) {co : α → ℝ} (hd : Tendsto co (u : Filter α) atTop)
    (m : δ → ∀ i, G i →+ G i →+ G i) (φ : ∀ i, Vec ι →+ G i)
    (π : ∀ j i, G i →+ F j i) (q : List κ) (h : ℝ) (hs : ∀ j, s j ≤ 1) (hz : 0 ≤ Z) :
    ∃! p, Point T tag code I m φ r π q h s hs Z hz p :=
  warm_quote T code hl ho (abs_of_nonneg hz).le φ m hd
    (menu T _ (rootSector r) π q (pitch h s Z) (pitch_le hs h hz))

omit [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)] [Fintype ι] in
theorem point_zero (a : Point T tag code I m φ r π q h s hs 0 le_rfl p₀) :
    Reads (motion T tag k d 0) I m (inputs φ (ports g) (fun _ => decode code))
      r π q (fun _ => h) (fun _ => le_refl h) p₀ := by
  have e : warm T tag k d 0 0 = motion T tag k d 0 := by
    unfold warm
    simp only [up_zero]
    exact Ctx.shift_zero _
  have eq : pitch h s 0 = fun _ => h := by funext j; simp [pitch]
  unfold Point at a
  rw [e] at a
  have changeCap : ∀ {b : ℝ} (f : κ → ℝ) (u : ∀ j, f j ≤ b),
      Reads (motion T tag k d 0) I m (inputs φ (ports g) (fun _ => decode code)) r π q f u p₀ →
      b = h → f = (fun _ => h) →
      Reads (motion T tag k d 0) I m (inputs φ (ports g) (fun _ => decode code))
        r π q (fun _ => h) (fun _ => le_refl h) p₀ := by
    intro b f u v e₁ e₂; subst b; subst f; exact v
  exact changeCap _ _ a (add_zero _) eq

end
end Erdos366.SharedEval
