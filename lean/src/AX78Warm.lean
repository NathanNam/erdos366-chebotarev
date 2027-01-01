import AX78Origin
import AX78Floor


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

def warm (T : Series u) (tag : β → Sector) (k : V → Type)
    [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)] (d : β → V → ℕ) (M z : ℝ) :=
  (motion T tag k d z).shift (fun _ => up M)

omit [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)] in
theorem recovered (T : Series u) (tag : β → Sector) (hc : Codes g d readout)
    {z M : ℝ} (h : |z| ≤ M) :
    (warm T tag k d M z).Assigns (X := fun _ => ∀ n, A n)
      (fun _ => background A tag) (fun _ => decode hc) := by
  refine ⟨.of_forall fun _ J x y => (env_decode tag hc J x y).mp,?_⟩
  unfold warm
  rw [Ctx.at_shift]
  have he : (0 : α → Plane) - (fun _ => up M) = fun _ => up (-M) := by
    funext i
    simp [up_neg]
  rw [he]
  exact (common_floor T tag k d h).map (Y := fun _ => ∀ n, A n) (fun _ => decode hc)

variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {δ : Type} {t : Tree β δ} [Fintype ι] [DecidableEq ι]

omit [∀ n, Nonempty (A n)] [∀ i, Finite (G i)] [DecidableEq ι] in
theorem recovered_inputs (T : Series u) (hc : Codes g d readout) (hl : labels tag t)
    {z M : ℝ} (h : |z| ≤ M) (φ : ∀ i, Vec ι →+ G i) :
    Stocks (warm T tag k d M z) (inputs φ (ports g) (fun _ => decode hc)) t := by
  obtain ⟨y,hy⟩ := finite_bounds g
  have a := recovered T tag hc h
  exact supplied_inputs (tagged_inputs hl g hy) a.1 (supplied_from_zero a.2 g t) φ

end
end Erdos366.DigitMotion
