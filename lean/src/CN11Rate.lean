import CN11Total
namespace Erdos366.RestoreGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
open scoped Classical
open Set Filter NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.SplitDigits Erdos366.BatchGate Erdos366.DigitPrice
attribute [local instance] Erdos366.Columns.library_profiles
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {Ω : World Z.series} {I : Sector}
local notation "p" => v.resPrime.val
open Erdos366.MarkerGate Erdos366.RegisterGate
open Erdos366.BaseChange Erdos366.TapPrice Erdos366.LeafScale
open Erdos366.RemovalGate Erdos366.ShadowGate
variable {β K : Type} [Fintype β] [Fintype K] {G : ℕ}
    {P Q : Z.ι → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx Z.series P} {Δ : Ctx Z.series Q}
    {tag : β → Sector} {c : β → ℝ} {ε t : ℝ} {R : List (Entry β E)}

/-- Only polynomial upper bounds are needed on count, relative sector
mass, enlarged log length, and log p. The packet count can grow freely. -/
def Growth (n G q : ℕ) (ω : ℝ) (tag : β → Sector) (ε : ℝ)
    (R₀ : K → List (Entry β E)) :=
  Real.log q ≤ (G:ℝ)^n ∧ ∀ a,
    ((R₀ a).length:ℝ) ≤ (G:ℝ)^n ∧ ∀ r ∈ R₀ a,
    (tag r.leaf).mass ≤ ω * (G:ℝ)^n ∧ Real.log (r.hi/r.lo) + 2*ε ≤ (G:ℝ)^n

theorem by_length {A : Type} (f : A → ℝ) (l : List A) (b : ℝ)
    (h : ∀ a ∈ l, f a ≤ b) : (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul, one_mul, add_comm _ b]
    exact add_le_add (h _ (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

omit [Fintype K] [Fintype β] in
theorem charge_le {n q : ℕ} (hq : q.Prime) {ω : ℝ} (hw : 0 < ω)
    (he : 0 ≤ ε) {R₀ : K → List (Entry β E)} (growth : Growth n G q ω tag ε R₀)
    (R : List (Entry β E)) (order : List K) :
    charge q G tag ε R₀ R order ≤
      (order.length * (batch G:ℝ) * ω) * ((G:ℝ)^(4*n) * Real.exp (-(G:ℝ)/2)) := by
  let B := (G:ℝ)^n
  let e := Real.exp (-(G:ℝ)/2)
  have hn : 0 ≤ B := by unfold B; positivity
  have hp : 0 ≤ e := (Real.exp_pos _).le
  have hb : 0 ≤ slack G q := slack_nonneg G hq
  have hs : slack G q ≤ e*B := mul_le_mul_of_nonneg_left growth.1 hp
  let unit := ω*B*(e*B)*B
  have hu : 0 ≤ unit := by unfold unit; positivity
  have one (a : K) : ((R₀ a).map (fee q G R tag ε)).sum ≤ B*unit := by
    refine le_trans (by_length _ _ unit ?_) (mul_le_mul_of_nonneg_right (growth.2 a).1 hu)
    intro r hr
    obtain ⟨mass,width⟩ := (growth.2 a).2 r hr
    have hw' : 0 ≤ Real.log (r.hi/r.lo) :=
      Real.log_nonneg ((one_le_div r.pos).mpr r.order)
    refine le_trans (fee_le hq G r he) ?_
    exact mul_le_mul (mul_le_mul mass hs hb (by positivity)) width (by positivity)
      (by positivity)
  unfold charge
  refine (mul_le_mul_of_nonneg_left (by_length _ order (B*unit) (fun a _ => one a))
    (by positivity : 0 ≤ (batch G:ℝ))).trans_eq ?_
  rw [Nat.mul_comm 4 n,pow_mul]
  unfold unit B e
  ring

end
end Erdos366.RestoreGate
