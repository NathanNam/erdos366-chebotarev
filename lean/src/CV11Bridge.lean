import CV11Mean
import CV11Table
import CU11Continue
namespace Erdos366.PacketCosts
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

open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate Erdos366.BillIdentity
open Erdos366.PacketFamily


variable {E : Type} [Field E] [NumberField E] {G : ℕ}
    {β K X : Type} [Fintype K] {tag : β → Sector} {A : Env X}

open Erdos366.MarkerFee
variable {v : FinPlace E} {D : ℕ} {C : ℝ}
  {t : Tree β Unit} {Y : Type} [Fintype Y] [Nonempty Y]
  {B : Env Y} {b : Family Y} {δ : 𝓞 E} {T : Test E B}
  {y : Y → K → Extension (batch G) δ}

theorem normalizer_pos (K : Type) [Fintype K] [Nonempty K]
    (hj : Centered (Erdos366.ShadowGate.radius G) (rootSector t)) :
    0 < (Fintype.card K:ℝ) * batch G * (rootSector t).mass := by
  have hω : 0 < (rootSector t).mass := by
    by_contra! hle
    have h0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 4 by norm_num) hle)
      (Real.exp_pos (2*(Real.log (G:ℝ))^4)).le
    exact (not_lt_of_ge h0) (lt_of_lt_of_le zero_lt_one (root_lower hj))
  exact mul_pos (mul_pos (by exact_mod_cast Fintype.card_pos)
    (Erdos366.LeafScale.batch_pos G)) hω

variable {Λ : Type} {V : Λ → Type} [∀ w, AddCommGroup (V w)]

/-- Boundedness of the actual cost function, before taking the dilation mean. -/
theorem reading_bdd (L : ScaledModel v 0) (off : Offers t B b y T)
    (g : ∀ w, (K → Extension (batch G) δ) →+ V w) (d : Λ → ℝ) (l : List Λ)
    (q : List (Mark E B)) :
    Mean.Bdd (fun a : Factor => reading (L.scale a.val a.property) B b y g d l q) := by
  have := bose
  have := profiles
  let O := tapList (off.2 g d l).choose d l
  let R := fun a : Factor => L.scale a.val a.property
  have bd := fun a : Factor => (R a).testPrice_at
  have h := (TestPrice.cost_bdd bd (T + (O + tests q))).sub (TestPrice.cost_bdd bd T)
  obtain ⟨k,hk⟩ := h
  refine ⟨overhead E K t G + k,fun a => ?_⟩
  have e := (off.2 g d l).choose_spec.2 (R a) q
  rw [lab_identity] at e
  let x := reading (R a) B b y g d l q
  let z := (R a).testPrice.cost (T + (O + tests q)) - (R a).testPrice.cost T
  calc
    |x| = |x - z + z| := by rw [sub_add_cancel]
    _ ≤ |x-z| + |z| := abs_add_le _ _
    _ ≤ _ := add_le_add e (hk a)

/-- Compare the actual price with any faithful table on this background. -/
theorem cost_error [Nonempty K] {L : ScaledModel v 0} {S : WindowPrice.System E}
    (repr : Represents S L) (off : Offers t B b y T)
    (g : ∀ w, (K → Extension (batch G) δ) →+ V w) (d : Λ → ℝ) (l : List Λ)
    (q : List (Mark E B)) (c : ℝ)
    (u : ∀ w, Table E B (rootSector t) (g w ∘ y))
    (h : Erdos366.ShadowGate.Ready D (finrank ℚ E) G C)
    (hd : depth t ≤ D) (hj : Centered (Erdos366.ShadowGate.radius G) (rootSector t)) :
    let N := (Fintype.card K:ℝ) * batch G * (rootSector t).mass
    |actualCost L B b y g d l q c N -
      Erdos366.BillIdentity.netCost S.C T (tapList u d l + tests q) c N| ≤ (G:ℝ)^(-C)/4 := by
  intro N
  let u' := (off.2 g d l).choose
  have avg := mean_error repr T (tapList u' d l) b y g d l q
    (fun Z => (off.2 g d l).choose_spec.2 Z q)
  rw [fixed_table S T (fun _ => rootSector t) y g u u' d l q c N]
  exact after_capacity avg (normalizer_pos K hj)
    (total_bound K finrank_pos h hd hj (coord_card E G))

theorem transfer_both {x y u w p a : ℝ} (left : |x-u| ≤ a/4)
    (right : |y-w| ≤ a/4) (comp : u ≤ w+p) :
    x ≤ y + (p + a/2) := by
  linarith only [(abs_le.mp left).2,(abs_le.mp right).1,comp]

end
end Erdos366.PacketCosts
