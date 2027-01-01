import CX11Fixed

namespace Erdos366.SourceCost
open Erdos366.DigitLifts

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

variable {E : Type} [Field E] [NumberField E] {β K : Type} {G : ℕ}
    {c : β → ℝ} {ε M : ℝ} {v : FinPlace E} {R : List (Entry β E)}
    {m : β → Multiplier E}

def bottom (c : β → ℝ) (ε : ℝ) (r : Entry β E) :=
  c r.leaf * r.lo * Real.exp (-ε)

def upper (c : β → ℝ) (ε : ℝ) (r : Entry β E) :=
  c r.leaf * r.hi * Real.exp ε

/-- Pointwise log coverage stated only with actual entries and endpoints. -/
def CoversCircle (p : ℕ) (R : List (Entry β E)) (c : β → ℝ) (ε : ℝ)
    (l : β) (g : Gal(E/ℚ)) : Prop :=
  ∀ x : ℝ, ∃ (n : ℤ) (r : Entry β E), r ∈ R ∧ r.leaf = l ∧ r.aut = g ∧
    Real.log (bottom c ε r) ≤ x + n * Real.log p ∧
    x + n * Real.log p ≤ Real.log (upper c ε r)

theorem periods {p : ℕ} {l : β} {g : Gal(E/ℚ)}
    (pos : ∀ a, 0 < c a) (tops : ∀ r ∈ R, r.height = marker G) :
    CoversCircle p R c ε l g ↔ LogPeriod p (matching R l g (marker G)) c ε := by
  have hp (r : Entry β E) : 0 < bottom c ε r :=
    mul_pos (mul_pos (pos _) r.pos) (Real.exp_pos _)
  have hu (r : Entry β E) : 0 < upper c ε r :=
    mul_pos (mul_pos (pos _) (r.pos.trans_le r.order)) (Real.exp_pos _)
  constructor
  · intro h x
    obtain ⟨n,r,hr,hl,hg,lo,hi⟩ := h x
    refine ⟨n,Real.exp (x+n*Real.log p),?_,Real.log_exp _⟩
    refine Set.mem_iUnion₂.mpr ⟨r,Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr hr,hl,hg,(tops r hr).ge⟩,?_,?_⟩
    · exact (Real.log_le_iff_le_exp (hp r)).mp lo
    · exact (Real.le_log_iff_exp_le (hu r)).mp hi
  · intro h x
    obtain ⟨n,z,mem,eq⟩ := h x
    obtain ⟨r,hr,lo,hi⟩ := Set.mem_iUnion₂.mp mem
    obtain ⟨a,hl,hg,_⟩ := Finset.mem_filter.mp hr
    have hz := (hp r).trans_le lo
    refine ⟨n,r,List.mem_toFinset.mp a,hl,hg,?_,?_⟩
    · exact (Real.log_le_log (hp r) lo).trans eq.le
    · exact eq.ge.trans (Real.log_le_log hz hi)

/-- Only the prime, generators, entry endpoints and geometric coverage are
input. The intermediate laboratory scale is determined here. -/
theorem step_of_bands (sp : Erdos366.BatchGate.Split E v.resPrime.val)
    (pos : ∀ a, 0 < c a) (hM : 0 < M)
    (tops : ∀ r ∈ R, r.height = marker G)
    (small : ∀ r ∈ R, upper c ε r ≤ M)
    (gen : ∀ l, Generates (over v) (used R l) (m l))
    (cover : ∀ l, ∀ g ∈ used R l, CoversCircle v.resPrime.val R c ε l g) :
    Step v (M * Real.exp ((G:ℝ)/2)) G R c ε M m :=
  ⟨sp,hM,rfl,pos,fun r hr =>
    ⟨(tops r hr).ge,fun _ h => h.2.trans (small r hr)⟩,
    gen,fun l g hg => (periods pos tops).mp (cover l g hg)⟩

theorem gap_of_bands {R₀ : K → List (Entry β E)}
    (tops : ∀ a, ∀ r ∈ R₀ a, r.height = marker G)
    (gap : ∀ a, ∀ r ∈ R₀ a, M * Real.exp G ≤ bottom c ε r) :
    ∀ a, ∀ r ∈ R₀ a, Earlier G M c ε r :=
  fun a r hr => ⟨(tops a r hr).le,fun _ h => (gap a r hr).trans h.1⟩

end
end Erdos366.SourceCost
