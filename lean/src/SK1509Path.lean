import SK1509Aligned
import SK1508End
import SK1507End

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


open Global366.GainLink.Packet

variable {k e : ℕ} (B : Board L E G k e)
  (sym : Alphabet d → Fin (k+1))
  (F : Update G δ Unit tag I tree) (m : Factors B)
  (start : (Fin G → Alphabet d) → Frame G δ Unit tag I tree)
  (t : Fin (lengthOf B) → ℝ)
  (p₀ : ℕ → ℕ) {cap W : ℝ} (U : Schedule1497 d p₀ cap G W)
  (r : List (Move1493 d G cap)) (j : Fin (G^2))

def arr1509 (a : Fin (U r j).p.A) (b : Alphabet d) :=
  let f := word1509 d p₀ r (U r j) (a,b)
  fromFrame1505 (frames B (sym ∘ f) F m (start f) (r.length + 1))

def represented1509 : Prop :=
  ∀ (r : List (Move1493 d G cap)), r.length < G → ∀ j : Fin (G^2),
    let p := (U r j).p
    ∀ z : Fin p.A × Alphabet d,
      let f := word1509 d p₀ r (U r j) z
      ((initial B (sym ∘ f) (picks1509 d r j) (r.length+1)).map
        (Erdos366.Phases.shift t)).Perm
        (list1502 G p.κ₀ p.pos (now d p z.2) ++ list1502 G 1 one_pos (p.old z.1))

variable (supply : Supply B) (pr : Finset Nat.Primes) {C V : ℝ} {w u power : ℕ}

omit [IsGalois ℚ E] in
theorem alignedPath1509 (valid : ∀ b p, Added b p (F b p))
    (H : Conditions B t C V w tag tree (share d)) (M : Rates B supply t m)
    (init : ∀ z, Sized V (start z)) (lim : heightAt V (G * stride B) ≤ C*(G:ℝ)^u)
    (steps : stride B ≤ G^power)
    (off : ∀ c, supply.p c ∉ support1501 pr ∧ ∀ b, supply.q c b ∉ support1501 pr)
    (hmarkers : represented1509 d B sym t p₀ U)
    (x₀ : Move1493 d G cap) (hx : (x₀::r).length < G) :
    aligned1507 d p₀ r x₀ (U r x₀.j) (U (x₀::r) j)
      (arr1509 d B sym F m start p₀ U r x₀.j)
      (arr1509 d B sym F m start p₀ U (x₀::r) j) pr C w u power hx := by
  intro e₀ f₀ he hf i
  let J := Part1498 (Alphabet d) (vacant1498 d r x₀ hx)
  let q := U r x₀.j
  let r' := U (x₀::r) j
  let a : Fin G := ⟨(x₀::r).length,hx⟩
  let pick := picks1509 d (x₀::r) j
  let word := fun z : J => word1509 d p₀ r q (e₀.symm (i,z))
  let signs := fun z : J => sym ∘ word z
  have match₀ (z : J) := alignWords1509 d p₀ r x₀ q r' hx e₀ f₀ he hf (i,z)
  have same (z : J) : signs z a = sym i := congrArg sym (match₀ z).2
  obtain ⟨h⟩ := pathWalk1508 d B signs pick F m (fun z => start (word z)) a t
    supply pr valid H M (fun z => init (word z)) lim steps off (sym i) same
  refine ⟨{ h with
    start := h.start
    finish := ?_
    origin := ?_
    result := ?_ }⟩
  · rw [h.finish]
    funext z
    change fromFrame1505 (frames B (sym ∘ word z) F m (start (word z)) (a.val+1)) = _
    rw [show word z = _ from (match₀ z).1]
    rfl
  · intro z
    refine (h.origin z).trans ?_
    unfold atList1508
    have hpick : initial B (signs z) pick a.val =
        initial B (signs z) (picks1509 d r x₀.j) a.val :=
      prefix_lists B (signs z) pick (signs z) _ _ (fun l hl =>
        ⟨rfl,Or.inr (oldPicks1509 d r x₀ j l hl).symm⟩)
    rw [hpick]
    exact hmarkers r (by simp only [List.length_cons] at hx; omega) x₀.j (e₀.symm (i,z))
  · intro z
    refine (h.result z).trans ?_
    unfold atList1508
    dsimp only [signs]
    rw [show word z = _ from (match₀ z).1]
    exact hmarkers (x₀::r) hx j (f₀.symm (i,z))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.arr1509
#print axioms Erdos366.Skeleton.Neutral.represented1509
#print axioms Erdos366.Skeleton.Neutral.alignedPath1509
