import AW78Arc
import AS76End
import LeafScale

namespace Erdos366.ShadowGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

def slack (G : ℕ) := (log G)^5
def radius (G : ℕ) := exp (-((log G)^4)) ^ 2 / 2
def marker (G : ℕ) := (G:ℝ)^300

theorem nodes_lt {β δ : Type} (t : Tree β δ) : nodes t < 2 ^ depth t := by
  induction t with
  | leaf => simp [nodes, depth]
  | node _ _ l r il ir =>
    rw [nodes,depth,pow_succ]
    have a := il.trans_le (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (le_max_left _ (depth r)))
    have b := ir.trans_le (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (le_max_right (depth l) _))
    omega

theorem root_lower {G : ℕ} {J : Sector} (hj : Erdos366.RawPacket.Centered (radius G) J) :
    1 ≤ 4 * J.mass * exp (2*(log G)^4) := by
  have ha : 0 < radius G := by unfold radius; positivity
  have hu : radius G ≤ 1 := by
    have h : exp (-((log G)^4)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    unfold radius
    nlinarith [exp_pos (-((log G)^4))]
  have hden : √(1 + radius G ^ 2) ≤ 2 := by
    apply sqrt_le_iff.mpr
    constructor <;> nlinarith
  have hm : radius G / 2 ≤ J.mass := by
    rw [Erdos366.RawPacket.centered_mass hj, sin_arctan]
    exact div_le_div_of_nonneg_left ha.le (by positivity) hden
  calc
    _ = 4 * (radius G / 2) * exp (2*(log G)^4) := by
      unfold radius
      rw [show 4 * (exp (-((log G)^4)) ^ 2 / 2 / 2) = exp (-((log G)^4)) * exp (-((log G)^4)) by ring,
          ← exp_add, ← exp_add]
      rw [show -((log (G:ℝ))^4) + -((log G)^4) + 2*(log G)^4 = 0 by ring, exp_zero]
    _ ≤ _ := by gcongr

def factor (D e : ℕ) : ℝ := 32 * 6^D * e

/-- This single deterministic cutoff controls all choices at the given depth. -/
def Ready (D e G : ℕ) (A : ℝ) :=
  4 ≤ log G ∧ 2*(305 + A + log (factor D e)) ≤ (log G)^4

theorem ready_eventually (D e : ℕ) (A : ℝ) : ∀ᶠ G in atTop, Ready D e G A := by
  have top : Tendsto (fun G : ℕ => (log G)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp log_top
  exact (log_top.eventually (eventually_ge_atTop 4)).and
    (top.eventually (eventually_ge_atTop _))

theorem log_budget {g K A : ℝ} (hg : 4 ≤ g) (hk : 1 ≤ K)
    (h : 2*(305 + A + log K) ≤ g^4) :
    log K + 300*g + 5*log g + (2*g^4 - g^5) ≤ g*(-A) := by
  have mon : log g ≤ g := by linarith [log_le_sub_one_of_pos (by linarith : 0 < g)]
  have c : log K ≤ g*log K := le_mul_of_one_le_left (log_nonneg hk) (by linarith)
  have first := mul_le_mul_of_nonneg_left h (show 0 ≤ g by linarith)
  have second := mul_le_mul_of_nonneg_right hg (show 0 ≤ g^4 by positivity)
  linarith only [mon,c,first,second]

theorem rate {D e G : ℕ} {A : ℝ} (he : 0 < e) (h : Ready D e G A) :
    factor D e * marker G * slack G * exp (2*(log G)^4 - slack G) ≤ (G:ℝ)^(-A) := by
  obtain ⟨hg,h⟩ := h
  have hG : (0:ℝ) < G := by
    by_contra! h'
    rw [le_antisymm h' (Nat.cast_nonneg _),log_zero] at hg
    norm_num at hg
  have one : 1 ≤ factor D e := by
    have h₁ : 1 ≤ (6:ℝ)^D := one_le_pow₀ (by norm_num)
    have h₂ : 1 ≤ (e:ℝ) := by exact_mod_cast he
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h₁) h₂
  have hp : 0 < factor D e := lt_of_lt_of_le zero_lt_one one
  unfold marker slack
  rw [Real.rpow_def_of_pos hG,← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
      log_exp,log_mul (by positivity) (by positivity),log_mul hp.ne' (by positivity),
      log_pow,log_pow]
  push_cast
  exact log_budget hg one h

/-- The scalar price, without the dilation and batch factors. -/
theorem unscaled {D e G : ℕ} {A : ℝ} {J : Sector}
    (he : 0 < e) (h : Ready D e G A) (hj : Erdos366.RawPacket.Centered (radius G) J) :
    8*(2:ℝ)^D*e*(3^D*marker G)*slack G*exp (-slack G) ≤ J.mass * (G:ℝ)^(-A) := by
  have hg := h.1
  have lo := root_lower hj
  have b := rate he h
  have hm := J.mass_pos
  have hp : 0 ≤ marker G := by unfold marker; positivity
  have hs : 0 ≤ slack G := by unfold slack; positivity
  calc
    _ ≤ (8*(2:ℝ)^D*e*(3^D*marker G)*slack G*exp (-slack G)) *
          (4 * J.mass * exp (2*(log G)^4)) := le_mul_of_one_le_right (by positivity) lo
    _ = J.mass * (factor D e * marker G * slack G * exp (2*(log G)^4 - slack G)) := by
      unfold factor
      rw [sub_eq_add_neg,exp_add,show (6:ℝ)^D = 2^D * 3^D by rw [← mul_pow]; norm_num]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left b hm.le

def cap {β δ : Type} (t : Tree β δ) (G : ℕ) := 3^depth t * marker G

/-- No inverse dilation is used. The zero case and the varying-scale case
therefore have the same pointwise bound. -/
theorem pointwise {β δ : Type} {t : Tree β δ} {ι : Type} [Fintype ι]
    {D e G : ℕ} {A s : ℝ} (he : 0 < e) (h : Ready D e G A)
    (hd : depth t ≤ D) (hj : Erdos366.RawPacket.Centered (radius G) (rootSector t))
    (hk : Fintype.card ι = batch G * e) (hs : 0 ≤ s) :
    Erdos366.BaseChange.width ι t s (cap t G) (slack G) ≤
      s * batch G * (rootSector t).mass * (G:ℝ)^(-A) := by
  have hg := h.1
  have ht : (nodes t:ℝ) ≤ 2^D := by
    exact_mod_cast (nodes_lt t).le.trans (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hd)
  have hc : cap t G ≤ 3^D * marker G := by
    unfold cap marker
    gcongr
    norm_num
  have h0 : 0 ≤ cap t G := by unfold cap marker; positivity
  have h1 : 0 ≤ slack G := by unfold slack; positivity
  rw [Erdos366.BaseChange.width,allowance,hk,Nat.cast_mul]
  calc
    _ ≤ (2:ℝ)^D * (8 * ((batch G:ℝ)*e) * (s * (3^D * marker G)) * slack G * exp (-slack G)) := by
      gcongr
    _ = s * batch G * (8*(2:ℝ)^D*e*(3^D*marker G)*slack G*exp (-slack G)) := by ring
    _ ≤ _ := by
      rw [mul_assoc (s * (batch G:ℝ)) (rootSector t).mass]
      exact mul_le_mul_of_nonneg_left (unscaled he h hj) (by positivity)

def budget {β δ α : Type} (u : Ultrafilter α) (t : Tree β δ) (G : ℕ) (A : ℝ)
    (d : α → ℝ) :=
  Asymptotic.mk u fun i => d i * batch G * (rootSector t).mass * (G:ℝ)^(-A)

theorem uniform_error {β δ α : Type} {t : Tree β δ} {ι : Type} [Fintype ι]
    {D e G : ℕ} {A : ℝ} (he : 0 < e) (h : Ready D e G A)
    (hd : depth t ≤ D) (hj : Erdos366.RawPacket.Centered (radius G) (rootSector t))
    (hk : Fintype.card ι = batch G * e) {u : Ultrafilter α} {d : α → ℝ}
    (hs : ∀ᶠ i in u, 0 ≤ d i) :
    Erdos366.BaseChange.error u ι t d (cap t G) (slack G) ≤ budget u t G A d := by
  apply Asymptotic.mk_mono
  filter_upwards [hs] with i hi
  exact pointwise he h hd hj hk hi

variable {β ι X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype ι] [DecidableEq ι] {U : Env X} {V : Env Y} {p : Path U V}
    {t : Tree β Unit} {x : β → X → Vec ι} {v : Y → Vec ι}
    {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
    [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx T P} {f : ∀ i, P i → X} {k : ∀ i, Copy (Γ.A i) Y}
    {Δ : Ctx T (fun i => (k i).V)} {D e G : ℕ} {A : ℝ}

def netCost (p : Path U V) (Γ : Ctx T P) (d : α → ℝ)
    {Z : α → Type} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)] (Δ : Ctx T Z) :=
  Δ.price - Γ.price - seeds T p d

def change (Γ : Ctx T P) (k : ∀ i, Copy (Γ.A i) Y)
    (Δ : Ctx T (fun i => (k i).V)) (l : List (Request T P)) :=
  sequential l Δ (fun i => (k i).run.back) - sequential l Γ (fun _ => id)

/-- This assertion holds for each admissible copy. The budget controls a
whole sequential list, without summing an error per reading. -/
def Within (p : Path U V) (Γ : Ctx T P) (k : ∀ i, Copy (Γ.A i) Y)
    (Δ : Ctx T (fun i => (k i).V)) (d : α → ℝ) (t : Tree β Unit) (G : ℕ) (A : ℝ) :=
  0 ≤ netCost p Γ d Δ ∧ netCost p Γ d Δ ≤ budget u t G A d ∧
  ∀ l : List (Request T P), |change Γ k Δ l| ≤ budget u t G A d

omit [Fintype X] [Nonempty X] [DecidableEq ι] in
theorem charge (he : 0 < e) (h : Ready D e G A) (hd : depth t ≤ D)
    (hj : Erdos366.RawPacket.Centered (radius G) (rootSector t))
    (hk : Fintype.card ι = batch G * e) {d : α → ℝ}
    (hs : ∀ᶠ i in u, 0 ≤ d i)
    (hc : Estimate p Γ k x t v d (cap t G) (slack G) f Δ) :
    Within p Γ k Δ d t G A := by
  have hb := uniform_error he h hd hj hk hs
  obtain ⟨_,_,_,_,⟨h0,h1⟩,h2,_⟩ := hc
  exact ⟨h0,h1.trans hb,fun l => (h2 l).trans hb⟩

/-- Take the standard part only after bounding the entire difference
between constants. The two large prices need not be bounded separately. -/
theorem divide {s M : ℝ} (hs : 0 < s) {z : Asymptotic u}
    (h : |z| ≤ Asymptotic.const u (s*M)) :
    z = Asymptotic.const u (Asymptotic.st z) ∧ |Asymptotic.st z / s| ≤ M := by
  have lo := (abs_le.mp h).1
  rw [← map_neg] at lo
  have hz := Asymptotic.const_st lo (abs_le.mp h).2
  refine ⟨hz.symm,?_⟩
  rw [abs_div,abs_of_pos hs,div_le_iff₀ hs,mul_comm M s,← Asymptotic.const_le (u:=u),
    Asymptotic.const_abs,hz]
  exact h

omit [Fintype X] [Nonempty X] in
theorem reported {s : ℝ} (hs : 0 < s)
    (h : Within p Γ k Δ (fun _ => s) t G A) :
    let m := (batch G:ℝ) * (rootSector t).mass * (G:ℝ)^(-A)
    let z := netCost p Γ (fun _ => s) Δ
    (0 ≤ Asymptotic.st z / s ∧ Asymptotic.st z / s ≤ m) ∧
      ∀ l : List (Request T P), |Asymptotic.st (change Γ k Δ l) / s| ≤ m := by
  intro m z
  have eq : budget u t G A (fun _ => s) = Asymptotic.const u (s*m) := by
    unfold budget
    rw [Asymptotic.mk_const]
    unfold m
    congr 1
    ring
  have hz : 0 ≤ z := h.1
  have b : |z| ≤ Asymptotic.const u (s*m) := by
    rw [abs_of_nonneg hz,← eq]
    exact h.2.1
  have r := divide hs b
  have hz' : 0 ≤ Asymptotic.st z := Asymptotic.const_nonneg.mp (r.1 ▸ hz : 0 ≤ Asymptotic.const u (Asymptotic.st z))
  refine ⟨⟨div_nonneg hz' hs.le,(le_abs_self _).trans r.2⟩,fun l => ?_⟩
  exact (divide hs ((h.2.2 l).trans_eq eq)).2

/-- A fixed design and one copy in each context, selected before the
dilations and all accuracy requests. Prices are also stated in reported
units whenever the common dilation is positive. -/
def UniformOver (p : Path U V) (I : Sector) (F : Unit → Law ι) (r : Design)
    (x : β → X → Vec ι) (t : Tree β Unit) (v : Y → Vec ι)
    (Γ : Ctx T P) (f : ∀ i, P i → X) (D e G : ℕ) :=
  ∃ k : ∀ i, Copy (Γ.A i) Y, Same p f Γ k I (slack G) (cap t G) F r x t v ∧
    ∀ d : α → ℝ, (∀ᶠ i in u, 0 ≤ d i) →
      ∃ Δ, Estimate p Γ k x t v d (cap t G) (slack G) f Δ ∧
        ∀ A : ℝ, Ready D e G A →
          Within p Γ k Δ d t G A ∧
          ∀ s : ℝ, 0 < s → d = (fun _ => s) →
            let m := (batch G:ℝ) * (rootSector t).mass * (G:ℝ)^(-A)
            let z := netCost p Γ d Δ
            (0 ≤ Asymptotic.st z / s ∧ Asymptotic.st z / s ≤ m) ∧
              ∀ l : List (Request T P), |Asymptotic.st (change Γ k Δ l) / s| ≤ m

omit [Fintype X] [Nonempty X] in
theorem upgrade {I : Sector} {F : Unit → Law ι} {r : Design}
    (he : 0 < e) (hd : depth t ≤ D)
    (hj : Erdos366.RawPacket.Centered (radius G) (rootSector t))
    (hk : Fintype.card ι = batch G * e)
    (o : Over p I (slack G) (cap t G) F r x t v Γ f) :
    UniformOver p I F r x t v Γ f D e G := by
  obtain ⟨k,h,all⟩ := o
  refine ⟨k,h,fun d hs => ?_⟩
  obtain ⟨Δ,hc⟩ := all d hs
  refine ⟨Δ,hc,fun A ha => ?_⟩
  have w := charge he ha hd hj hk hs hc
  refine ⟨w,?_⟩
  rintro s hpos rfl
  exact reported hpos w

/-- The threshold is chosen before the tree, batch coordinates and input
table. The same sites work in every context extension. -/
theorem uniform_shadow (D e : ℕ) (he : 0 < e) (A : ℝ) :
    ∀ᶠ G : ℕ in atTop, Ready D e G A ∧
    ∀ {X ι R β : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι] [Ring R]
      {U : Env X} {I : Sector} {t : Tree β Unit} {x : β → X → Vec ι} {a₀ : β → ℝ}
      (basis : Vec ι ≃+ R), Fintype.card ι = batch G * e → depth t ≤ D →
      Erdos366.RawPacket.Centered (radius G) (rootSector t) →
      Ordered I t → Inputs U x a₀ t →
    let H := cap t G
    let F : Unit → Law ι := fun _ => coordinates basis
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V : Env Y) (p : Path U V)
      (v : Y → Vec ι) (r : Design),
      Form I (slack G) H F x t p v ∧ Layout I (slack G) H F r x t p v ∧
      V.Typed (rootSector t) v ∧ (∀ y, Bound (sizeCost (slack G) F a₀ t) (v y)) ∧
      Priced (slack G) H x t p v ∧
      ∀ {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
        [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
        (Γ : Ctx T P) (f : ∀ i, P i → X), Γ.Local (fun _ => U) f → Supplied Γ f x t →
        UniformOver p I F r x t v Γ f D e G ∧
        (∀ {Q : α → Type} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] {Ξ : Ctx T Q}
          {j : ∀ i, Q i → P i}, Γ.Ext Ξ j → UniformOver p I F r x t v Ξ (fun i => f i ∘ j i) D e G) ∧
        ∀ {k : ∀ i, Copy (Γ.A i) Y} {Δ : Ctx T (fun i => (k i).V)}
          {s : ℝ}, 0 ≤ s → Estimate p Γ k x t v (fun _ => s) H (slack G) f Δ →
          (AtZero Γ f ∨ Determines x t) →
        ∀ {L : α → Type} [∀ i, Finite (L i)] [∀ i, Ring (L i)] (φ : ∀ i, R →+* L i),
          let W := canonical Δ
          let w := sample Δ (fun i => (k i).top)
          let m : Unit → ∀ i, L i →+ L i →+ L i := fun _ _ => AddMonoidHom.mul
          let y := fun n => image W (backVal W p w) (reduced basis φ) (x n)
          Covers W I m y (s*H) t (image W w (reduced basis φ) v) ∧
          ∀ z, Realizes W I m y t z → W.At (up (s*marker G)) (image W w (reduced basis φ) v - z) := by
  filter_upwards [ready_eventually D e A] with G h
  refine ⟨h,?_⟩
  intro X ι R β _ _ _ _ _ U I t x a₀ basis hk hd hj ht hx H F
  have hs : 1 ≤ slack G := one_le_pow₀ (by linarith [h.1] : 1 ≤ log G)
  have hm : 0 ≤ marker G := by unfold marker; positivity
  obtain ⟨Y,_,_,V,p,v,r,form,lay,ty,bound,price,main⟩ := fixed_cuts basis hs hm ht hx
  refine ⟨Y,_,_,V,p,v,r,form,lay,ty,bound,price,?_⟩
  intro α u T P _ _ Γ f loc sup
  obtain ⟨h0,h1,h2⟩ := main Γ f loc sup
  refine ⟨upgrade he hd hj hk h0,?_,?_⟩
  · intro Q _ _ Ξ j ext
    exact upgrade he hd hj hk (h1 ext)
  · intro k Δ s hpos cost hz L _ _ φ
    exact h2 hpos cost hz φ

end
end Erdos366.ShadowGate
