import AX78Convex
import AX78Warm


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

theorem shifted_bound {P X : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {Γ Δ Ξ : Ctx T P} {A₀ : ∀ i, Env (X i)} {f : ∀ i, P i → X i}
    {L H W : Internal.Read T A₀} {t : ℝ} {s : α → Plane}
    (e₀ : Γ.A = Ξ.A) (e₁ : Δ.A = Ξ.A)
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ i, Body.Slide t (Γ.b i) (Δ.b i) (Ξ.b i))
    (hp : Ξ.price = (1-t) • Γ.price + t • Δ.price)
    (a : (Γ.shift s).Assigns A₀ f) (b : (Δ.shift s).Assigns A₀ f) (c : (Ξ.shift s).Assigns A₀ f)
    (h : Internal.Read.Interp t L H W) :
    (Ξ.shift s).eval W f ≤ (1-t) • (Γ.shift s).eval L f + t • (Δ.shift s).eval H f := by
  refine increment_bound e₀ e₁ ht ?_ ?_ a b c h
  · exact .of_forall fun i => by
      simpa only [Ctx.shift_b,← add_smul,sub_add_cancel,one_smul] using (hb i).shift (s i) (s i)
  · simp only [Ctx.price_shift,e₀,e₁,hp,smul_add]
    rw [add_add_add_comm ((1-t) • Γ.price),← add_smul,sub_add_cancel,one_smul]

abbrev TableRead (T : Series u) (tag : β → Sector) (A : β → Type)
    [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)] :=
  Internal.Read T (X := fun _ => ∀ n, A n) (fun _ => background A tag)

def valAt (T : Series u) (tag : β → Sector) (hc : Codes g d readout) (M z : ℝ)
    (W : TableRead T tag A) :=
  (warm T tag k d M z).eval W (fun _ => decode hc)

theorem moving_interp (hc : Codes g d readout) {M x y t : ℝ}
    {L H W : TableRead T tag A}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : |x| ≤ M) (hy : |y| ≤ M)
    (hm : |(1-t)*x+t*y| ≤ M) (h : Internal.Read.Interp t L H W) :
    valAt T tag hc M ((1-t)*x+t*y) W ≤
      (1-t) • valAt T tag hc M x L + t • valAt T tag hc M y H :=
  shifted_bound (Γ := motion T tag k d x) (Δ := motion T tag k d y)
    (Ξ := motion T tag k d ((1-t)*x+t*y)) (s := fun _ => up M)
    (same_env ..) (same_env ..) ht (motion_slide T tag k d x y t) (baseline_mix ..)
    (recovered T tag hc hx) (recovered T tag hc hy) (recovered T tag hc hm) h

theorem secant (hc : Codes g d readout) {M Z a b c : ℝ} {L H W : TableRead T tag A}
    (hM : |2*Z| ≤ M) (h : Internal.Read.Interp (1/2) L H W)
    (ea : valAt T tag hc M 0 L ≤ Asymptotic.const u a)
    (eb : Asymptotic.const u b ≤ valAt T tag hc M Z W)
    (ec : valAt T tag hc M (2*Z) H ≤ Asymptotic.const u c) : 2*b ≤ a+c := by
  have eq : (1 - 1/2)*0 + 1/2*(2*Z) = Z := by ring
  have hz : |Z| ≤ M := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hM
    linarith [abs_nonneg Z]
  have h0 : |(0:ℝ)| ≤ M := by rw [abs_zero]; exact (abs_nonneg _).trans hM
  have v := moving_interp hc (show (1/2:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    h0 hM (by rw [eq]; exact hz) h
  rw [eq,show (1:ℝ)-1/2 = 1/2 by norm_num] at v
  have q := (eb.trans v).trans (add_le_add (smul_le_smul_of_nonneg_left ea
    (show (0:ℝ) ≤ 1/2 by norm_num)) (smul_le_smul_of_nonneg_left ec
    (show (0:ℝ) ≤ 1/2 by norm_num)))
  rw [← Asymptotic.const_mul,← Asymptotic.const_mul,← map_add,Asymptotic.const_le] at q
  linarith

end
end Erdos366.DigitMotion
