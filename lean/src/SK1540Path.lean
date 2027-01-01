import SK1531End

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

open Global366.GainLink.Packet

open Erdos366.Phases Erdos366.GroupOrder Erdos366.Paths Erdos366.SingleRuns
set_option maxHeartbeats 8900000
set_option maxRecDepth 20000

variable (p₀ : ℕ → ℕ) {cap W : ℝ}

def blank1540 (q : Array1497Wide d p₀ ([] : List (Move1493Wide d G cap)) W) :
    Array1497Wide d p₀ ([] : List (Move1493Wide d G cap)) W where
  p := { q.p with current := fun _ => ∅, old := fun _ => ∅ }
  word := q.word
  width := q.width
  top := q.top

def seed1540 (start : (Fin G → Alphabet d) → Frame G δ Unit tag I tree)
    (q : Array1497Wide d p₀ ([] : List (Move1493Wide d G cap)) W)
    (a : Fin q.p.A) (b : Alphabet d) : Cell1504 G δ tag I tree :=
  fromFrame1505 (start (word1509Wide d p₀ [] q (a,b)))

omit [IsGalois ℚ E] in
theorem unlabelled1540 (q : Array1497Wide d p₀ ([] : List (Move1493Wide d G cap)) W)
    (c : Alphabet d) : now d (blank1540 d p₀ q).p c = ∅ := by
  rcases c with (i|i)|i <;> rfl

variable {k e : ℕ} (B : Board L E G k e)
  (sym : Alphabet d → Fin (k+1))
  (F : Update G δ Unit tag I tree) (m : Factors B)
  (start : (Fin G → Alphabet d) → Frame G δ Unit tag I tree)
  (t : Fin (lengthOf B) → ℝ)
  (U : Schedule1497Wide d p₀ cap G W)
  (j : Fin (G^2))

variable (supply : Supply B) (pr : Finset Nat.Primes) {C V : ℝ} {w u power : ℕ}

omit [IsGalois ℚ E] in
theorem rootWalk1540 (valid : ∀ b p, Added b p (F b p))
    (H : Conditions B t C V w tag tree (share d)) (M : Rates B supply t m)
    (init : ∀ z, Sized V (start z)) (lim : heightAt V (G * stride B) ≤ C*(G:ℝ)^u)
    (steps : stride B ≤ G^power)
    (off : ∀ c, supply.p c ∉ support1501 pr ∧ ∀ b, supply.q c b ∉ support1501 pr)
    (hmarkers : represented1509Wide d B sym t p₀ U) (hg : 0 < G) (i : Alphabet d) :
    let q := U [] j
    let e₀ := Equiv.prodComm (Fin q.p.A) (Alphabet d)
    linked1506 d pr C w u power (prime1498Wide d p₀ [] (blank1540 d p₀ q)).p
      (prime1498Wide d p₀ [] q).p (seed1540 d p₀ start q)
      (arr1509Wide d B sym F m start p₀ U [] j) e₀ e₀ i := by
  intro q e₀
  let a : Fin G := ⟨0,hg⟩
  let word := fun z : Fin q.p.A => word1509Wide d p₀ [] q (z,i)
  let signs := fun z => sym ∘ word z
  have same (z : Fin q.p.A) : signs z a = sym i := congrArg sym (putHere1509 a (q.word z) i)
  obtain ⟨h⟩ := pathWalk1508 d B signs (picks1509Wide d [] j) F m (fun z => start (word z)) a t
    supply pr valid H M (fun z => init (word z)) lim steps off (sym i) same
  refine ⟨{ h with
    start := ?_
    finish := h.finish
    origin := ?_
    result := ?_ }⟩
  · rw [h.start]
    funext z
    change fromFrame1505 (frames B (signs z) F m (start (word z)) 0) = _
    rw [frames]
    rfl
  · intro z
    refine (h.origin z).trans ?_
    change ((initial B (signs z) (picks1509Wide d [] j) 0).map _).Perm
      (list1502 G q.p.κ₀ q.p.pos (now d (blank1540 d p₀ q).p i) ++ list1502 G 1 one_pos ∅)
    simp [Erdos366.Paths.initial,unlabelled1540,list1502]
  · intro z
    exact (h.result z).trans (hmarkers [] hg j (z,i))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.blank1540
#print axioms Erdos366.Skeleton.Neutral.seed1540
#print axioms Erdos366.Skeleton.Neutral.unlabelled1540
#print axioms Erdos366.Skeleton.Neutral.rootWalk1540
