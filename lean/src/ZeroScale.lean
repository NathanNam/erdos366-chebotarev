import CN11Final
import OAI.NumberTheory.Beal.WindowPrice.Test

namespace Erdos366.ZeroScale
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open scoped Classical
open Real Filter NumberField OAI.NumberTheory.Beal
open Erdos366.RegisterGate Erdos366.MarkerGate Erdos366.SplitDigits Erdos366.RestoreGate

/-- Spectral 3145, not the reciprocal-argument multiplexed constant. -/
def paperPsi (s : ℝ) : ℝ :=
  (s * (1 - Real.eulerMascheroniConstant + Real.log (s / (s - 1))) + Real.log (s - 1)) /
    (2 * (s - 1))

theorem paperPsi_eq {s : ℝ} (hs : 1 < s) :
    paperPsi s = WindowPrice.psi (1 / s) +
      (1 - Real.eulerMascheroniConstant) / (2 * (s - 1)) := by
  have h : 0 < s := zero_lt_one.trans hs
  have d : 0 < s-1 := sub_pos.mpr hs
  have hsub : 1 - 1 / s = (s-1)/s := by field_simp
  unfold paperPsi WindowPrice.psi
  rw [hsub, Real.log_div d.ne' h.ne', Real.log_div h.ne' d.ne', one_div, Real.log_inv]
  field_simp
  ring

def allowance (δ : ℝ) : ℝ := ((1 + 1 / δ)^2 + 1) / 2

theorem allowance_nonneg (δ : ℝ) : 0 ≤ allowance δ := by unfold allowance; positivity

theorem paperPsi_le {s δ : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hl : δ ≤ Real.log s) :
    paperPsi s ≤ allowance δ := by
  have hd := hl.trans (Real.log_le_sub_one_of_pos hs)
  have dp := hδ.trans_le hd
  have hk := (one_div_le_one_div_of_le hδ hd)
  have he : 1 - Real.eulerMascheroniConstant + Real.log (s / (s-1)) ≤ 1 + 1/δ := by
    have ht := Real.log_le_sub_one_of_pos (div_pos hs dp)
    have hf : s / (s-1) = 1 + 1 / (s-1) := by field_simp; ring
    rw [hf] at ht ⊢
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hf : s ≤ (s-1) * (1 + 1/δ) := by
    have hi : 1 ≤ (s-1) * (1/δ) := by
      rw [← mul_div_assoc, mul_one]
      exact (one_le_div hδ).mpr hd
    linarith
  have hm := mul_le_mul_of_nonneg_right hf (show 0 ≤ 1 + 1/δ by positivity)
  have hu := (mul_le_mul_of_nonneg_left he hs.le).trans hm
  unfold paperPsi allowance
  rw [div_le_iff₀ (by positivity : 0 < 2 * (s-1))]
  linarith [Real.log_le_sub_one_of_pos dp]

/-- The root logarithm uses only the assignment average. -/
def rms {X : Type} [Fintype X] (x : X → ℝ) : ℝ :=
  Real.log (Real.sqrt (1 + (∑ a, (x a)^2) / Fintype.card X))

theorem total_le {X : Type} [Fintype X] (x : X → ℝ) (B : ℝ) (h : ∀ a, x a ≤ B) :
    (∑ a, x a) ≤ Fintype.card X * B := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (f := x) (g := fun _ => B) fun a _ => h a)

theorem rms_le {X : Type} [Fintype X] [Nonempty X] (x : X → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hx : ∀ a, 0 ≤ x a) (h : ∀ a, Real.log (max 1 (x a)) ≤ B) :
    rms x ≤ B + 1 := by
  have hg : ∀ a, (x a)^2 ≤ (Real.exp B)^2 := by
    intro a
    have hm : 0 < max 1 (x a) := zero_lt_one.trans_le (le_max_left ..)
    have hl := (le_max_right 1 (x a)).trans ((Real.log_le_iff_le_exp hm).mp (h a))
    exact pow_le_pow_left₀ (hx a) hl _
  have hav : (∑ a, (x a)^2) / (Fintype.card X : ℝ) ≤ (Real.exp B)^2 := by
    apply (div_le_iff₀ (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X))).mpr
    rw [mul_comm]
    exact total_le _ _ hg
  have hs : 0 < 1 + (∑ a, (x a)^2) / (Fintype.card X : ℝ) := by positivity
  unfold rms
  apply (Real.log_le_iff_le_exp (Real.sqrt_pos_of_pos hs)).mpr
  apply (Real.sqrt_le_iff).mpr
  refine ⟨(Real.exp_pos _).le,?_⟩
  have he : 1 ≤ Real.exp B := by simpa using Real.exp_le_exp.mpr hb
  have ho : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  rw [Real.exp_add,mul_pow]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) ho 2)
    (sq_nonneg (Real.exp B))
  nlinarith [sq_nonneg (Real.exp B - 1)]

variable {E β : Type} [Field E] [NumberField E]

def lower (c : β → ℝ) (ε : ℝ) (r : Entry β E) := c r.leaf * r.lo * Real.exp (-ε)
def upper (c : β → ℝ) (ε : ℝ) (r : Entry β E) := c r.leaf * r.hi * Real.exp ε

/-- Lower edge, lower log length and the reciprocal width at the exact scale of Step. -/
theorem band_bounds {G : ℕ} {M κ ε δ : ℝ} {c : β → ℝ} {r : Entry β E}
    (hc : ∀ l, 0 < c l) (he : 0 ≤ ε) (hm : 0 < M) (hk : κ = M * Real.exp ((G:ℝ)/2))
    (sep : Earlier G M c ε r) (hlen : δ ≤ Real.log (r.hi/r.lo)) :
    0 < upper c ε r / lower c ε r ∧ δ ≤ Real.log (upper c ε r / lower c ε r) ∧
    0 ≤ κ * (1 / lower c ε r - 1 / upper c ε r) ∧
    κ * (1 / lower c ε r - 1 / upper c ε r) ≤ Real.exp (-(G:ℝ)/2) := by
  have clo := hc r.leaf
  have a := r.pos
  have b := a.trans_le r.order
  have lp : 0 < lower c ε r := by unfold lower; positivity
  have le : lower c ε r ≤ upper c ε r :=
    mul_le_mul (mul_le_mul_of_nonneg_left r.order clo.le)
      (Real.exp_le_exp.mpr (by linarith : -ε ≤ ε)) (Real.exp_pos _).le (by positivity)
  have up := lp.trans_le le
  have pos : 0 < κ := by rw [hk]; positivity
  have sep' : M * Real.exp G ≤ lower c ε r :=
    sep.2 _ (show lower c ε r ∈ bandOf c ε r from ⟨le_rfl,le⟩)
  refine ⟨div_pos up lp,?_,mul_nonneg pos.le (sub_nonneg.mpr
    (one_div_le_one_div_of_le lp le)),?_⟩
  · rw [Real.log_div up.ne' lp.ne']
    unfold lower upper
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,Real.log_exp,
      Real.log_mul clo.ne' b.ne',Real.log_mul clo.ne' a.ne']
    rw [Real.log_div b.ne' a.ne'] at hlen
    linarith
  · refine (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity : 0 ≤ 1 / upper c ε r))
      pos.le).trans ?_
    rw [← mul_div_assoc, mul_one, div_le_iff₀ lp]
    exact ratio hk sep'

open OAI.NumberTheory.Beal.Cone
variable {N b : ℕ} {X V : Type}

/-- The same assignments can be used across all packets in the test.
The embedding and the chosen automorphism are applied in that order of composition. -/
structure Data (E β X V : Type) [Field E] [NumberField E] (N b : ℕ) where
  tag : β → Sector
  R : Fin N → List (Entry β E)
  x : Fin N → β → Fin b → X → E
  σ : V → E →+* ℂ
  weight : V → ℝ
  c : β → ℝ
  ε : ℝ
  M : ℝ
  κ : ℝ
  ω : ℝ

variable [Fintype X] [Fintype V]

/-- One common coefficient for the three polynomial bounds. M is the *new*
frequency ceiling M′, as in Earlier. The integral-window and background
assumptions of the product formula are needed separately. -/
structure Control (T : Data E β X V N b) (G n : ℕ) (C δ : ℝ) : Prop where
  ref : 0 < T.ω
  weight : ∀ v, 0 ≤ T.weight v
  total : ∑ v, T.weight v = 1
  positive : 0 < T.M
  scale : T.κ = T.M * Real.exp ((G:ℝ)/2)
  coeff : ∀ l, 0 < T.c l
  eps : 0 ≤ T.ε
  count : ∀ i, ((T.R i).length : ℝ) ≤ C * G
  old : ∀ i, ∀ r ∈ T.R i, Earlier G T.M T.c T.ε r
  length : ∀ i, ∀ r ∈ T.R i, δ ≤ Real.log (r.hi / r.lo)
  mass : ∀ i, ∀ r ∈ T.R i, (T.tag r.leaf).mass ≤ T.ω * C
  moderate : ∀ i l k a (τ : E →+* ℂ),
    Real.log (max 1 ‖τ (T.x i l k a)‖) ≤ C * (G:ℝ)^n

/-- Exact mode M charge in Spectral 3144 before the average over infinite places. -/
def priceM (T : Data E β X V N b) (v : V) (i : Fin N) (k : Fin b) (r : Entry β E) : ℝ :=
  let l := lower T.c T.ε r
  let u := upper T.c T.ε r
  T.κ * (1/l - 1/u) * (T.tag r.leaf).mass *
    (rms (fun a => ‖T.σ v (r.aut (T.x i r.leaf k a))‖) + paperPsi (u/l))

def arch (T : Data E β X V N b) : ℝ :=
  ∑ v, T.weight v * ∑ i, ∑ k, ((T.R i).map (priceM T v i k)).sum

def units (T : Data E β X V N b) : ℝ := (N:ℝ) * b * T.ω

def factor (G n : ℕ) (C δ : ℝ) : ℝ :=
  (G:ℝ) * C^2 * (C * (G:ℝ)^n + 1 + allowance δ) * Real.exp (-(G:ℝ)/2)

variable [Nonempty X] {G n : ℕ} {C δ : ℝ} {T : Data E β X V N b}

theorem priceM_le (h : Control T G n C δ) (hc : 0 ≤ C) (hd : 0 < δ)
    (v : V) (i : Fin N) (k : Fin b) (r : Entry β E) (hr : r ∈ T.R i) :
    priceM T v i k r ≤ Real.exp (-(G:ℝ)/2) * (T.ω * C) *
      (C * (G:ℝ)^n + 1 + allowance δ) := by
  obtain ⟨pos,len,lo,hi⟩ := band_bounds h.coeff h.eps h.positive h.scale (h.old i r hr)
    (h.length i r hr)
  have aux := rms_le (fun a => ‖T.σ v (r.aut (T.x i r.leaf k a))‖)
    (show 0 ≤ C * (G:ℝ)^n by positivity) (fun _ => norm_nonneg _)
    (fun a => h.moderate i r.leaf k a ((T.σ v).comp r.aut.toRingHom))
  have cap := add_le_add aux (paperPsi_le hd pos len)
  have mass := (T.tag r.leaf).mass_pos.le
  have hp := allowance_nonneg δ
  exact (mul_le_mul_of_nonneg_left cap (mul_nonneg lo mass)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul hi (h.mass i r hr) mass (Real.exp_pos _).le)
       (by positivity))

theorem arch_le (h : Control T G n C δ) (hc : 0 ≤ C) (hd : 0 < δ) :
    arch T ≤ units T * factor G n C δ := by
  let U := Real.exp (-(G:ℝ)/2) * (T.ω * C) * (C * (G:ℝ)^n + 1 + allowance δ)
  have hw := h.ref
  have hp := allowance_nonneg δ
  have hu : 0 ≤ U := by unfold U; positivity
  have per (v : V) (i : Fin N) (k : Fin b) :
      ((T.R i).map (priceM T v i k)).sum ≤ C * G * U :=
    (by_length _ _ _ (priceM_le h hc hd v i k)).trans
      (mul_le_mul_of_nonneg_right (h.count i) hu)
  have allV (v : V) : (∑ i, ∑ k, ((T.R i).map (priceM T v i k)).sum) ≤
      units T * factor G n C δ := by
    have z := total_le (fun i : Fin N => ∑ k, ((T.R i).map (priceM T v i k)).sum)
      ((Fintype.card (Fin b):ℝ) * (C * G * U)) (fun i => total_le _ _ (per v i))
    rw [Fintype.card_fin,Fintype.card_fin] at z
    refine z.trans (le_of_eq ?_)
    unfold U units factor
    ring
  calc
    arch T ≤ ∑ v, T.weight v * (units T * factor G n C δ) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (allV v) (h.weight v)
    _ = _ := by rw [← Finset.sum_mul, h.total, one_mul]

/-- The threshold may depend on the field degree e, the fixed growth parameters
and the requested power. There is no dependence on the number or maps of tests. -/
theorem factor_negligible (A : ℝ) (n : ℕ) {C e δ : ℝ} (he : 0 < e) :
    ∀ᶠ G : ℕ in atTop, factor G n C δ * e ≤ 1 / (G:ℝ)^A := by
  let K := e*C^2*(C+1+allowance δ)
  have hk : ∀ᶠ G : ℕ in atTop, K ≤ (G:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop K)
  filter_upwards [hk,fast A (n+1),eventually_ge_atTop 1] with G hg ha h1
  have hp : (1:ℝ) ≤ G := by exact_mod_cast h1
  have hpow : (1:ℝ) ≤ (G:ℝ)^n := one_le_pow₀ hp
  have hd := allowance_nonneg δ
  have hb : C * (G:ℝ)^n + 1 + allowance δ ≤ (C + 1 + allowance δ) * (G:ℝ)^n := by
    linarith [mul_le_mul_of_nonneg_left hpow hd]
  calc
    factor G n C δ * e =
        (G:ℝ) * (e*C^2) * (C*(G:ℝ)^n + 1 + allowance δ) * Real.exp (-(G:ℝ)/2) := by
          unfold factor
          ring
    _ ≤ (G:ℝ) * (e*C^2) * ((C+1+allowance δ) * (G:ℝ)^n) * Real.exp (-(G:ℝ)/2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
    _ = K * (G:ℝ)^(n+1) * Real.exp (-(G:ℝ)/2) := by unfold K; ring
    _ ≤ (G:ℝ) * (G:ℝ)^(n+1) * Real.exp (-(G:ℝ)/2) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg (by positivity))
            (by positivity)
    _ ≤ (G:ℝ)^(4*(n+1)) * Real.exp (-(G:ℝ)/2) := by
          rw [← pow_succ']
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (by omega)) (by positivity)
    _ ≤ _ := ha

/-- The field-degree factor clears the single weight 1/e of the finite place.
All archimedean weights are inside arch. -/
theorem old_error (h : Control T G n C δ) (hc : 0 ≤ C) (hd : 0 < δ)
    {e A : ℝ} (he : 0 < e) (rate : factor G n C δ * e ≤ 1 / (G:ℝ)^A)
    {zero mean : ℝ} (pf : (zero - mean) / e ≤ arch T) :
    zero - mean ≤ units T * (1 / (G:ℝ)^A) := by
  have hp := h.ref
  have hu : 0 ≤ units T := by unfold units; positivity
  have hh := (div_le_iff₀ he).mp (pf.trans (arch_le h hc hd))
  rw [mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left rate hu)

/-- Only the laws on bounded functions are used. The values on unbounded
functions, if present in a representative, are never constrained. -/
def Bdd {I : Type} (f : I → ℝ) := ∃ m : ℝ, ∀ i, |f i| ≤ m

structure Mean (I : Type) where
  avg : (I → ℝ) → ℝ
  const : ∀ c, avg (fun _ => c) = c
  mono : ∀ {f g}, Bdd f → Bdd g → (∀ i, f i ≤ g i) → avg f ≤ avg g
  shift : ∀ {f}, Bdd f → ∀ c, avg (fun i => f i + c) = avg f + c

variable {D : Type} {P : D → Type}

theorem bdd_const {I : Type} (c : ℝ) : Bdd (fun _ : I => c) :=
  ⟨|c|,fun _ => le_rfl⟩

theorem bdd_shift {I : Type} {f : I → ℝ} (hf : Bdd f) (c : ℝ) :
    Bdd (fun i => f i + c) := by
  obtain ⟨m,hm⟩ := hf
  exact ⟨m+|c|,fun i => (abs_add_le _ _).trans (add_le_add_left (hm i) _)⟩

theorem bdd_inner (μ : ∀ d, Mean (P d)) {f : ∀ d, P d → ℝ}
    (hf : ∃ m : ℝ, ∀ d p, |f d p| ≤ m) :
    Bdd (fun d => (μ d).avg (f d)) := by
  obtain ⟨m,hm⟩ := hf
  refine ⟨m,fun d => abs_le.mpr ⟨?_,?_⟩⟩
  · have h := (μ d).mono (bdd_const (-m)) (show Bdd (f d) from ⟨m,hm d⟩)
      (fun p => (abs_le.mp (hm d p)).1)
    rwa [(μ d).const] at h
  · have h := (μ d).mono (show Bdd (f d) from ⟨m,hm d⟩) (bdd_const m)
      (fun p => (abs_le.mp (hm d p)).2)
    rwa [(μ d).const] at h

/-- Use domination pointwise before averaging. The permitted error is common
to the systems. There is no need to assume a comparison of averages. -/
theorem average_step (μ : ∀ d, Mean (P d)) (ν : Mean D)
    (f g : ∀ d, P d → ℝ) (z : D → ℝ)
    (hf : ∃ m : ℝ, ∀ d p, |f d p| ≤ m) (hz : Bdd z)
    {U B B' η : ℝ} (hu : 0 < U)
    (step : ∀ d p, (f d p - B) / U ≤ (g d p - B') / U + η)
    (dom : ∀ d p, g d p ≤ z d) :
    ν.avg (fun d => (μ d).avg (f d)) ≤ ν.avg z + (B - B' + η * U) := by
  have h : ∀ d, (μ d).avg (f d) ≤ z d + (B - B' + η * U) := by
    intro d
    have hf' : Bdd (f d) := by
      obtain ⟨m,hm⟩ := hf
      exact ⟨m,hm d⟩
    refine ((μ d).mono hf' (bdd_const (z d + (B - B' + η * U))) ?_).trans_eq
      ((μ d).const _)
    intro p
    have hm := (div_le_iff₀ hu).mp (step d p)
    rw [add_mul,div_mul_cancel₀ _ hu.ne'] at hm
    linarith [dom d p]
  exact (ν.mono (bdd_inner μ hf) (bdd_shift hz _) h).trans_eq (ν.shift hz _)

/-- Conditional return to scale zero with the source's single-place mode-M
inequality and pointwise domination. Costs have already had their paired
tap backgrounds subtracted. B and B' are the two total marker capacities. -/
theorem return_bound (h : Control T G n C δ) (hc : 0 ≤ C) (hd : 0 < δ)
    (hN : 0 < N) (hb : 0 < b) {e A : ℝ} (he : 0 < e)
    (rate : factor G n C δ * e ≤ 1 / (G:ℝ)^A)
    (μ : ∀ d, Mean (P d)) (ν : Mean D)
    (old new : ∀ d, P d → ℝ) (z z' : D → ℝ)
    (ho : ∃ m : ℝ, ∀ d p, |old d p| ≤ m) (hz : Bdd z')
    (B B' η : ℝ)
    (step : ∀ d p, (old d p - B) / units T ≤ (new d p - B') / units T + η)
    (dom : ∀ d p, new d p ≤ z' d)
    (pf : (ν.avg z - ν.avg (fun d => (μ d).avg (old d))) / e ≤ arch T) :
    (ν.avg z - B) / units T ≤ (ν.avg z' - B') / units T + η + 1 / (G:ℝ)^A := by
  have hw := h.ref
  have hu : 0 < units T := by unfold units; positivity
  have hlo := old_error h hc hd he rate pf
  have hhi := average_step μ ν old new z' ho hz hu step dom
  rw [div_le_iff₀ hu,add_mul,add_mul,div_mul_cancel₀ _ hu.ne']
  linarith

/-- N, b, the number of tests, their maps, the assignment cardinality and
the choice of populations are all outside the dependence of the threshold. -/
theorem return_eventually (A : ℝ) (n : ℕ) {C δ e : ℝ}
    (hc : 0 ≤ C) (hd : 0 < δ) (he : 0 < e) :
    ∀ᶠ G : ℕ in atTop, ∀ {E β X V : Type} [Field E] [NumberField E]
      [Fintype X] [Nonempty X] [Fintype V] {N b : ℕ} (T : Data E β X V N b),
      Control T G n C δ → 0 < N → 0 < b →
      ∀ {D : Type} {P : D → Type} (μ : ∀ d, Mean (P d)) (ν : Mean D)
        (old new : ∀ d, P d → ℝ) (z z' : D → ℝ),
        (∃ m : ℝ, ∀ d p, |old d p| ≤ m) → Bdd z' →
        ∀ B B' η : ℝ,
          (∀ d p, (old d p - B) / units T ≤ (new d p - B') / units T + η) →
          (∀ d p, new d p ≤ z' d) →
          (ν.avg z - ν.avg (fun d => (μ d).avg (old d))) / e ≤ arch T →
          (ν.avg z - B) / units T ≤ (ν.avg z' - B') / units T + η + 1 / (G:ℝ)^A := by
  filter_upwards [factor_negligible (δ := δ) (C := C) A n he] with G rate
  intro E β X V _ _ _ _ _ N b T h hN hb D P μ ν
  exact return_bound h hc hd hN hb he rate μ ν
end
end Erdos366.ZeroScale
