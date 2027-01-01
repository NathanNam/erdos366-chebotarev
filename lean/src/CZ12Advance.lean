import CZ12Frame
import CZ12Slot

namespace Erdos366.RunFactors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts
variable {E : Type} [Field E] [NumberField E] {p : ℕ}

open Erdos366.SourceCost Erdos366.UniformStep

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

variable {β K : Type} [Fintype β] [Fintype K] [Nonempty K]
  {G : ℕ} {δ : 𝓞 E} {tag : β → Sector} {I : Sector} {t : Tree β Unit}

variable {C H V : ℝ} {D n s : ℕ} {R : List (Entry β E)}
  {R₀ : K → List (Entry β E)} {c : β → ℝ} {m : β → Multiplier E}

/-- Static marker and size conditions. No alphabets or prices occur here. -/
def Layout (G : ℕ) (C : ℝ) (n : ℕ) (tag : β → Sector) (t : Tree β Unit)
    (c : β → ℝ) (p : ℕ) (R₀ : K → List (Entry β E)) (R : List (Entry β E)) : Prop :=
  R ≠ [] ∧ (∀ a, ∀ r ∈ R₀ a, r.height = marker G) ∧ Separate G c R₀ R ∧
  (∀ r ∈ R, r.height = marker G) ∧ (R.length:ℝ) ≤ C*G ∧
  (∀ r ∈ R, (tag r.leaf).mass ≤ (rootSector t).mass * C) ∧
  Real.log p ≤ C * Real.log G ^ n ∧ (∀ a, ((R₀ a).length:ℝ) ≤ C*G) ∧
  (∀ a, ∀ r ∈ R₀ a, (tag r.leaf).mass ≤ (rootSector t).mass * C) ∧
  (∀ a, ∀ r ∈ R₀ a, width r ≤ C * Real.log G ^ n) ∧
  (∀ a, ∀ r ∈ R₀ a, 1/C ≤ width r) ∧ (∀ r ∈ R, 0 < width r)

theorem advance_size (hg : 2 ≤ (G:ℝ)) (hl : 1 ≤ Real.log G)
    (one : 1 ≤ V) (fixed : Real.log (fieldCost E) ≤ V) (pos : ∀ i, 0 < c i)
    (slot : Slot G V p R m) (layout : Layout G C n tag t c p R₀ R)
    {q q' : Frame G δ K tag I t} (link : Added m q q') (j : ℕ)
    (old : Sized (2*V*(j+1)) q) : Sized (2*V*((j:ℝ)+1+1)) q' := by
  obtain ⟨ne,_,gap,top,_⟩ := layout
  obtain ⟨v,M,hp,st,_⟩ := slot_step hg hl pos ne gap top slot
  cases link with
  | mk ds left free ns right fresh chg =>
    have f : Follows ds ns V :=
      ⟨m,v,M * Real.exp ((G:ℝ)/2),pad G,M,R,c,chg.2.1,st,slot.2.2.1,by rw [hp]; exact slot.2.2.2.1⟩
    exact one_more one fixed j f old

theorem advance_test
    (ht : Ordered I t) (lab : labels tag t)
    (hd : depth t ≤ D) (centered : Centered (Erdos366.ShadowGate.radius G) (rootSector t))
    (pos : ∀ i, 0 < c i)
    (slot : Slot G V p R m) (layout : Layout G C n tag t c p R₀ R)
    {q q' : Frame G δ K tag I t} (link : Added m q q') (old : Sized (C*(G:ℝ)^s) q)
    (order : List K) (all : ∀ a, a ∈ order) (size : order.length = Fintype.card K)
    {Λ : Type} {W : Λ → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (𝓞 E) (W i)]
    (support : Set ℕ) (outside : p ∉ support) (kind : ∀ i, Output E support (W i))
    (φ : ∀ i, (K → Extension (batch G) δ) →ₗ[𝓞 E] W i)
    (d : Λ → ℝ) (hh : ∀ i, 0 ≤ d i ∧ d i ≤ testTop G) (l : List Λ) :
    Move C D n s (observe q order φ d l c R₀)
      (observe q' order φ d l c (fun a => R₀ a ++ R)) := by
  obtain ⟨sp,placed,_,_,v,gen⟩ := slot
  obtain ⟨ne,heights,gap,top,num,wt,lp,count,mass,longest,lengths,extra⟩ := layout
  cases link with
  | mk ds left free ns right fresh chg =>
    have split : Erdos366.BatchGate.Split E v.val.resPrime.val := by rw [v.property];exact sp
    exact Move.step ds δ ht lab left m ns right chg hd centered split pos ne heights gap gen
      (by rw [v.property];exact placed) top num wt (by rw [v.property];exact lp)
      count mass longest order all size support (by rw [v.property];exact outside)
      kind φ d hh l old lengths extra

end
end Erdos366.RunFactors
