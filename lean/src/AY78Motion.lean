import AY78Shift
import AY78Tree
import AX78Evaluate
import AX78Model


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

omit [∀ i, Finite (G i)] in
theorem stock_table (T : Series u) (hl : labels tag r) (g : ∀ n, A n → Vec ι)
    (φ : ∀ i, Vec ι →+ G i) :
    Stocks (letters T tag A) (inputs φ (ports g) (fun _ => id)) r := by
  obtain ⟨ys,hys⟩ := finite_bounds g
  obtain ⟨_,hf,_,sup⟩ := raw_floor T tag g r
  exact supplied_inputs (tagged_inputs hl g hys) hf sup φ

theorem moving_bound (code : Codes g d readout) (hl : labels tag r) (ho : Ordered I r)
    {co : α → ℝ} (hd : Tendsto co (u : Filter α) atTop)
    (ht : t ∈ Set.Icc (0:ℝ) 1) {x y z M N O : ℝ}
    (hx : |x| ≤ M) (hy : |y| ≤ N) (hz : |z| ≤ O)
    (he : z = (1-t)*x+t*y) (hs : O = (1-t)*M+t*N)
    (h : ∀ j ∈ q, c j = (1-t)*a j + t*b j)
    (r₀ : Reads (warm T tag k d M x) I m (inputs φ (ports g) (fun _ => decode code))
      r π q a ha p₀)
    (r₁ : Reads (warm T tag k d N y) I m (inputs φ (ports g) (fun _ => decode code))
      r π q b hb p₁)
    (rm : Reads (warm T tag k d O z) I m (inputs φ (ports g) (fun _ => decode code))
      r π q c hc pm) :
    pm ≤ (1-t) • p₀ + t • p₁ := by
  subst z
  have al : Aligned t (motion T tag k d x) (motion T tag k d y)
      (motion T tag k d ((1-t)*x+t*y)) :=
    ⟨same_env ..,same_env ..,.of_forall (motion_slide T tag k d x y t)⟩
  exact tree_bound (w := inputs φ (ports g) (fun _ => id)) (f := fun _ => decode code)
    (A := fun _ => background A tag) ht ho (recovered_inputs T code hl hx φ)
    (recovered_inputs T code hl hy φ) (recovered_inputs T code hl hz φ)
    (shift_aligned al hs) (recovered T tag code hx) (recovered T tag code hy)
    (recovered T tag code hz) hd (stock_table T hl g φ)
    (shift_price al hs (baseline_mix T tag k d x y t)) h r₀ r₁ rm

end
end Erdos366.SharedEval
