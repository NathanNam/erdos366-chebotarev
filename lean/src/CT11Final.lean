import CT11Joint
import CT11Both
namespace Erdos366.PacketFamily
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Module Erdos366.LinearGate Erdos366.DigitPrice Erdos366.ReturnGate
open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.ShadowHeight
open Erdos366.WidthRange Erdos366.RawPacket Erdos366.RingGate
set_option maxHeartbeats 10500000
set_option maxRecDepth 11500
open Erdos366.RawPacket Erdos366.ShadowField Erdos366.ShadowProduct
open Erdos366.RingGate Erdos366.ImageGate
variable {E : Type} [Field E] [NumberField E] {G : ℕ}
    {β K X : Type} [Fintype β] {tag : β → Sector} {A : Env X} {t : Tree β Unit}
variable [Fintype X] [Nonempty X] [Fintype K] {I : Sector}
    {Y : Type} [Fintype Y] [Nonempty Y] {B : Env Y}
    {j : Y → X} {b : Family Y} {δ : 𝓞 E} {hb : 0 < batch G}
open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate Erdos366.BillIdentity
variable [Nonempty K] {Z : Type} [Fintype Z] [Nonempty Z]
  {D n : ℕ} {v₀ : FinPlace E} {ξ ε M C U η : ℝ} {m : β → Multiplier E}
  {R₀ : K → List (Entry β E)} {R : List (Entry β E)} {c : β → ℝ}
  {B' : Env Z} {b' : Family Z}
  {k : Z → X × Erdos366.DigitPrice.Box K (batch G) (fun l => Residue (m l))}
  {ds : K → Erdos366.TwoCuts.Leaves E G tag A}
  {ns : K → Erdos366.TwoCuts.Leaves E G tag (A.prod (digits K G tag m))}
  {y : Y → K → Extension (batch G) δ} {z : Z → K → Extension (batch G) δ}

/-- Apply the zero-scale transfer on the two installations from both.
The only fee in this inequality is the displayed old test fee. -/
theorem fixed_cold
    {T : Test E B} {T' : Test E B'}
    (lhs : Side ds hb δ I t B j b y) (rhs : Side ns hb δ I t B' k b' z)
    (off : Offers t B b y T) (off' : Offers t B' b' z T')
    (ex : ∀ {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) (a : K),
      Expanded m a ((ds a).data L) (with_digits m (ns a) L))
    (rate : Adequate E D G n C)
    (hd : depth t ≤ D) (hj : Centered (Erdos366.ShadowGate.radius G) (rootSector t))
    (ht : Ordered I t) (tagged : labels tag t)
    (step : Step v₀ ξ G R c ε M m) (he : 0 ≤ ε)
    (sep : ∀ a, ∀ r ∈ R₀ a, Earlier G M c ε r)
    (top : ∀ s ∈ R, s.height = marker G)
    (num : (R.length:ℝ) ≤ U*G)
    (wt : ∀ s ∈ R, (tag s.leaf).mass ≤ (rootSector t).mass * U)
    (period : ∀ l, ∀ g ∈ used R l, nominal R l g ≤ Real.log v₀.resPrime.val + η)
    (growth : Growth n G v₀.resPrime.val (rootSector t).mass tag ε R₀)
    (order : List K) (all : ∀ a, a ∈ order) (size : order.length = Fintype.card K)
    {Λ : Type} {V : Λ → Type} [∀ l, AddCommGroup (V l)] [∀ l, Module (𝓞 E) (V l)]
    (ok : ∀ l, Admits (V l)) (good : ∀ l, Allowed v₀.resPrime.val (V l))
    (φ : ∀ l, (K → Extension (batch G) δ) →ₗ[𝓞 E] V l)
    (d : Λ → ℝ) (hh : ∀ l, 0 ≤ d l ∧ d l ≤ testTop G) (l : List Λ)
    (hn : 0 ≤ η) (hu : 0 ≤ U)
    (width : ∀ a, ∀ r ∈ expand (batch G) (R₀ a ++ []),
      c r.1.leaf * r.1.lo * Real.exp (-ε) < c r.1.leaf * r.1.hi * Real.exp ε)
    (width' : ∀ a, ∀ r ∈ expand (batch G) (R₀ a ++ R),
      c r.1.leaf * r.1.lo * Real.exp (-ε) < c r.1.leaf * r.1.hi * Real.exp ε) :
    let q := (Erdos366.TwoCuts.plan ds lhs.1 step.2.2.2.1 width).marks order
    let q' := (Erdos366.TwoCuts.plan ns rhs.1 step.2.2.2.1 width').marks order
    let N := (Fintype.card K:ℝ) * batch G * (rootSector t).mass
    let u := (off.2 (fun w => (φ w).toAddMonoidHom) d l).choose
    let u' := (off'.2 (fun w => (φ w).toAddMonoidHom) d l).choose
    (tapList u d l).Taps ∧ (tapList u' d l).Taps ∧
      ∀ S : WindowPrice.System E,
      Erdos366.BillIdentity.netCost S.C T (tapList u d l + tests q)
          (∑ i, capacity (batch G) tag ε (R₀ i)) N ≤
        Erdos366.BillIdentity.netCost S.C T' (tapList u' d l + tests q')
          (∑ i, capacity (batch G) tag ε (R₀ i ++ R)) N +
        (loss G n C U η ε + (G:ℝ)^(-C)/2) +
        ξ * ((tapList u d l + tests q).fee / v₀.place.weight) / N := by
  intro q q' N u u'
  let g := fun w => (φ w).toAddMonoidHom
  obtain ⟨tu,old⟩ := (off.2 g d l).choose_spec
  obtain ⟨tu',new⟩ := (off'.2 g d l).choose_spec
  have hξ : 0 < ξ := by
    rw [step.2.2.1]
    exact mul_pos step.2.1 (Real.exp_pos _)
  have hw : 0 < (rootSector t).mass := by
    by_contra! hle
    have h0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 4 by norm_num) hle)
      (Real.exp_pos (2*(Real.log (G:ℝ))^4)).le
    exact (not_lt_of_ge h0) (lt_of_lt_of_le zero_lt_one (root_lower hj))
  have pos : 0 < N := mul_pos (mul_pos (by exact_mod_cast Fintype.card_pos)
    (by exact_mod_cast hb)) hw
  have total : overhead E K t G ≤ N * ((G:ℝ)^(-C)/4) :=
    total_bound K finrank_pos rate.1 hd hj (coord_card E G)
  refine ⟨tu,tu',fun S => ?_⟩
  apply approx_cold (v := v₀) (R := R) (R₀ := R₀) (tag := tag) (c := c)
    S hξ off.1 tu off'.1 tu' he hn hw hu pos
  intro L
  obtain ⟨H,h⟩ := actual_pair L lhs rhs (ex L) rate hd hj ht tagged step he sep top
    num wt period growth order all size ok good φ d hh l
  have change' := schedule_eq L (Erdos366.TwoCuts.plan ns rhs.1 step.2.2.2.1 width')
    (fun a => with_digits m (ns a) L) order (fun _ => k) (fun _ => id)
    (fun _ _ _ _ _ _ => rfl)
  rw [fixed_schedule ds lhs.1 step.2.2.2.1 width L order, change'] at h
  exact ⟨_,_,H,h,paired_error (old L q) (new L q') total⟩

end
end Erdos366.PacketFamily
