import CY11Apply
import Alphabets

namespace Erdos366.UniformStep
open Erdos366.DigitLifts Erdos366.SourceCost

noncomputable section
open Erdos366.PacketCosts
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

open Erdos366.MarkerFee

open OAI.NumberTheory.Beal.Profile
open Erdos366.FreshGate (raw)
open scoped NumberField


open Erdos366.MomentProof Erdos366.BatchGate
open scoped Topology
variable (E : Type) [Field E] [NumberField E] {β : Type} [Fintype β]

/-- Keep the common matrix and the local digit bijections. Each packet
may take its own indices, all before choosing an ordered shadow tree. -/
def Ready (G : ℕ) (S : Finset ℕ) (c : β → ℝ) (d₀ p d : ℕ) (hb : 0 < batch G) : Prop :=
  let s := Erdos366.BatchGate.Places E (insert p S)
  let H := sourceH S p d₀
  let W := fun x y j => Erdos366.BatchGate.width (H x y j) p (batch G) d
  ∃ (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ),
    Prepared (Erdos366.RingGate.actual s hb δ h) ∧
    ∃ M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E),
    ∀ (K : Type) [Fintype K] [Nonempty K] (tag : β → Sector)
      (x y j : K → ℕ) (_hj : ∀ a, j a ≤ x a),
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (A : Env X)
      (ds : K → Erdos366.TwoCuts.Leaves E G tag A),
      Independent ds ∧
      (∀ a, (ds a).M = M ∧
        ∃ n : β → ↥s → ℕ,
          (∀ l v, (n l v : ℝ) = c l * lengths s (H (x a) (y a) (j a)) p (batch G) d v) ∧
          Labels (Erdos366.RingGate.actual s hb δ h) M (ds a).L n ∧
          ∀ l, LogPrices E (c l * W (x a) (y a) (j a)) (Real.log G) ((ds a).L l)) ∧
      (∀ B : ℝ, (∀ a l, c l * W (x a) (y a) (j a) + 3*(Real.log G)^3 ≤ B) → Envelope ds B) ∧
      ∀ (I : Sector) (t : Tree β Unit), Ordered I t → labels tag t →
        ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (B : Env Y)
          (i : Y → X) (b : Family Y) (out : Y → K → Extension (batch G) δ),
          Formed ds δ I t B i b out

theorem raw_input {G : ℕ} {S : Finset ℕ} {c : β → ℝ} {d₀ p d : ℕ} {hb : 0 < batch G}
    (hg : 4 ≤ Real.log G)
    (source : SourceAt E S c d₀ (batch G) p d (Real.log G) hb) :
    Ready E G S c d₀ p d hb := by
  obtain ⟨δ,h,prep,M,hm,all⟩ := source
  refine ⟨δ,h,prep,M,?_⟩
  intro K _ _ tag x y j hj
  choose L n hn labels' logs using fun a => all (x a) (y a) (j a) (hj a)
  let fin : ∀ a l, Fintype ↥(L a l) := fun a l => by
    haveI := (logs a l).1
    exact Fintype.ofFinite _
  let ne : ∀ a l, Nonempty ↥(L a l) := fun a l => by
    by_contra! emp
    have : IsEmpty ↥(L a l) := emp
    have pos := (logs a l).2.1
    simp at pos
  let X := ∀ a, ∀ l, ↥(L a l)
  let A : Env X := Env.pi fun a => Erdos366.RawPacket.background (fun l => ↥(L a l)) tag
  let u := fun a l => c l * Erdos366.BatchGate.width
    (sourceH S p d₀ (x a) (y a) (j a)) p (batch G) d + 3*(Real.log G)^3
  have hlog (a : K) (l : β) (z : ↥(L a l)) i (σ : E →+* ℂ) :
      Real.log (max 1 ‖σ (z.val i)‖) ≤ u a l := (logs a l).2.2.2.1 _ z.property i σ
  let ds : K → Erdos366.TwoCuts.Leaves E G tag A := fun a => {
    M := M
    L := L a
    fin := fin a
    ne := ne a
    a := fun l => max 0 (u a l)
    hm := fun l i j σ => (le_max_right _ _).trans
      ((Real.log_le_iff_le_exp (by positivity)).mp (hm l i j σ))
    ha := fun _ => le_max_left _ _
    hl := fun l z i σ => (le_max_right _ _).trans
      ((Real.log_le_iff_le_exp (by positivity)).mp ((hlog a l z i σ).trans (le_max_right _ _)))
    f := fun z => z a
    loc := fun _ _ _ h => h a }
  have : Fintype X := by unfold X; infer_instance
  have : Nonempty X := ⟨fun a l => (ne a l).some⟩
  exact ⟨X,inferInstance,inferInstance,A,ds,
    ⟨⟨fun _ _ h => h,fun z => ⟨z,rfl⟩⟩,fun _ _ _ h => h⟩,
    fun a => ⟨rfl,n a,hn a,labels' a,logs a⟩,
    fun _ h a l z i σ => (le_max_right _ _).trans
      ((Real.log_le_iff_le_exp (by positivity)).mp ((hlog a l z i σ).trans (h a l))),
    fun _ _ ht lab => make_packets ds δ hg ht lab⟩

/-- The original alphabet theorem now feeds the independent input directly,
with a common matrix across widths and all assignment coordinates retained. -/
theorem fresh_source [IsTotallyComplex E] [IsGalois ℚ E] (S : Finset ℕ) (hs : PrimeSet S)
    {c : β → ℝ} {a : β → ℕ} {d₀ : ℕ} (h₀ : 0 < d₀)
    (hc : ∀ l, 0 < c l) (hc' : ∀ l, c l ≤ 1) (ha : ∀ l, c l*d₀ = (a l:ℝ)) :
    ∃ p : ℕ → ℕ, Tendsto (fun G => Real.log (p G) / (Real.log (G:ℝ))^3) atTop (𝓝 1) ∧
    Tendsto (fun G => (Erdos366.LeafScale.digits (finrank ℚ E) d₀ G:ℝ) / batch G) atTop
      (𝓝 (1 / (4*(finrank ℚ E:ℝ)))) ∧
    ∀ A : ℝ, ∀ᶠ G in atTop, (p G).Prime ∧ p G ∉ S ∧ Erdos366.BatchGate.Split E (p G) ∧
      3*Erdos366.MomentProof.bump (Real.log G) ≤ (G:ℝ)^(-A) ∧
      ∃ hb : 0 < batch G, Ready E G S c d₀ (p G)
        (Erdos366.LeafScale.digits (finrank ℚ E) d₀ G) hb := by
  obtain ⟨p,hp,hd,k⟩ := source_alphabets E S hs h₀ hc hc' ha
  refine ⟨p,hp,hd,fun A => ?_⟩
  filter_upwards [k A, log_large 4] with G source hg
  obtain ⟨prime,out,split,err,hb,h⟩ := source
  exact ⟨prime,out,split,err,hb,raw_input E hg h⟩

end
end Erdos366.UniformStep
