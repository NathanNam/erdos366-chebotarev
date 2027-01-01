import SK1862End
import SK1841End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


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

open Erdos366.PacketFamily
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000

open Erdos366.SourceCost Erdos366.PacketCosts Erdos366.RunFactors
open Erdos366.RingGate Erdos366.ShadowField Erdos366.RawPacket Erdos366.ImageGate
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts


open Erdos366.UniformStep Erdos366.MarkerFee Erdos366.BillIdentity
open scoped BigOperators NumberField

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tree : Tree L Unit}
  


open Module Erdos366.LinearGate Erdos366.ReturnGate Erdos366.RestoreGate
open Erdos366.ShadowHeight Erdos366.WidthRange Erdos366.ShadowProduct
open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate OAI.NumberTheory.Beal.Profile


open Erdos366.Phases Erdos366.GroupOrder Erdos366.Paths Erdos366.SingleRuns

variable {J : Type} {k e : ℕ}
  (B : Board L E G k e) (s : J → Signs G k) (j : Picks G)
  (F : Update1843 G δ tag I tree) (m : Factors1856 B)
  (start : J → Frame G δ Unit tag I tree) (a : Fin G)
  (t : Fin (lengthOf B) → ℝ)


variable (supply : Supply1856 B) (pr : Finset Nat.Primes)
  {C V : ℝ} {w u power : ℕ}

omit [IsGalois ℚ E] in
theorem pathWalk1863 (valid : ∀ b p, Safe1842 b p → Added1837 b p (F b p))
    (H : Conditions B t C V w tag tree (share d)) (M : Rates1856 B supply t m)
    (init : ∀ i, Sized V (start i)) (lim : Erdos366.Paths.heightAt V (G * stride B) ≤ C*(G:ℝ)^u)
    (steps : stride B ≤ G^power)
    (off : ∀ σ, supply.p σ ∉ support1501 pr ∧ ∀ b, supply.q σ b ∉ support1501 pr)
    (σ : Fin (k+1)) (hs : ∀ i, s i a = σ) :
    Nonempty (Walk1841 d pr C w u power
      (atFrame1862 B s F m start a.val) (atFrame1862 B s F m start (a.val + 1))
      (atList1508 B s j t a.val) (atList1508 B s j t (a.val + 1))) := by
  let R := fun r => Erdos366.SingleRuns.translated B σ a (j a) t (clip1508 B σ r)
  let p := fun r => Erdos366.SingleRuns.prime B σ (supply.p σ) (supply.q σ) (clip1508 B σ r)
  refine ⟨{
    k := count B σ + 1
    size := (step_le B σ).trans steps
    a := p
    μ := fun r => m a σ (clip1508 B σ r)
    R := R
    x₁ := partialList1508 B s j a t
    path := intermediate1862 B s F m start a
    start := rfl
    finish := funext fun i => lastFrame1862 B s F m start a i (hs i)
    origin := fun _ => .refl _
    result := fun i => by rw [lastList1508 B s j a t i (hs i)]
    off := fun r _ => Erdos366.SingleRuns.outside B σ _ _ (off σ).1 (off σ).2 (clip1508 B σ r)
    move := ?_
    sizeBefore := ?_
    step := ?_
    layout := ?_
    add := fun r hr i => addOne1508 B s j a t i (hs i) r hr
  }⟩
  · intro r hr i
    obtain ⟨v,_,_,ok⟩ := ((M a σ).1 (j a) (clip1508 B σ r)).1
    have e := (ok F valid (fun n => toFrame1505 (intermediate1862 B s F m start a n i))
      (pathUpdate1862 B s F m start a i (hs i))).2
    have h : (clip1508 B σ r).val = r := min_eq_left (by omega)
    rw [h] at e
    exact e
  · intro r hr i
    rw [intermediate1862,unpack1505]
    exact sizeWalk1861 B (s i) F m (start i) a j valid H M (init i) lim r
      (by rw [hs]; exact hr.le)
  · intro r hr
    obtain ⟨v,hv,⟨sp,hp,gen⟩,ok⟩ := ((M a σ).1 (j a) (clip1508 B σ r)).1
    refine ⟨v,hv,sp,hp,gen,?_⟩
    intro i
    have e := (ok F valid (fun n => toFrame1505 (intermediate1862 B s F m start a n i))
      (pathUpdate1862 B s F m start a i (hs i))).1
    have h : (clip1508 B σ r).val = r := min_eq_left (by omega)
    rw [h] at e
    exact e
  · intro r hr i
    dsimp only [p,R]
    rw [← hs i]
    let z : Steps B (s i a) := ⟨r,by rw [hs]; exact hr⟩
    have hz : clip1508 B (s i a) r = z := Fin.ext (min_eq_left (by rw [hs]; omega))
    rw [hz]
    exact layouts_at1860 B (s i) m a j H M Unit z

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pathWalk1863
