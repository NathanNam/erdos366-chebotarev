import CQ11Marker
namespace Erdos366.BillIdentity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw ProbeRequest)
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate Erdos366.SplitDigits
open Erdos366.ReturnGate Erdos366.LinearGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
variable {β X : Type} {A : Env X} {d : ℕ}
    {F : β → Set (Fin d → 𝓞 E)} {tag : β → Sector} {c : β → ℝ} {ε : ℝ}

/-- A static input to the packet register. The letter itself, before
applying the automorphism, must be typed in the designated sector. -/
def fixedMark (s : X → ∀ l, ↥(F l)) (r : Entry β E) (k : Fin d)
    (ht : A.Typed (tag r.leaf) (fun x => (s x r.leaf).val k))
    (hc : 0 < c r.leaf)
    (hw : c r.leaf*r.lo*Real.exp (-ε) < c r.leaf*r.hi*Real.exp ε) : Mark E A where
  I := tag r.leaf
  f := fun x => RingOfIntegers.mapRingHom r.aut.toRingHom ((s x r.leaf).val k)
  h := fun _ _ h => congrArg (RingOfIntegers.mapRingHom r.aut.toRingHom) (ht h)
  D := ⟨_,_,mul_pos (mul_pos hc r.pos) (Real.exp_pos _), hw⟩
  top := r.height

/-- This is an equality of the complete raw requests, including the
actual probe representative, port, conjugate and seed. -/
theorem fixed_ticket (L : ScaledModel v κ) (s : X → ∀ l, ↥(F l))
    (r : Entry β E) (k : Fin d)
    (ht : A.Typed (tag r.leaf) (fun x => (s x r.leaf).val k))
    (hc : 0 < c r.leaf)
    (hw : c r.leaf*r.lo*Real.exp (-ε) < c r.leaf*r.hi*Real.exp ε) :
    along (P := fun _ => ∀ l, ↥(F l)) (Q := fun _ => X) (fun _ => s)
      (ticket (I := fun z : Entry β E × Fin d => tag z.1.leaf)
        (windowAt L tag c ε) (readRaw L (incl v) F) (r,k)) =
      (fixedMark (tag := tag) (c := c) (ε := ε) s r k ht hc hw).ask L := by
  have eq : (fun (i : L.ι) (x : X) => readRaw L (incl v) F (r,k) i (s x)) =
      fun i x => L.glob i (RingOfIntegers.mapRingHom r.aut.toRingHom ((s x r.leaf).val k)) :=
    funext fun i => funext fun x => SplitDigits.actual L r.aut _ i
  exact congrArg (fun f : ∀ i, X → L.R i =>
    (⟨L.R, raw (windowAt L tag c ε (r,k)), f⟩ : Request L.series (fun _ => X))) eq

end
end Erdos366.BillIdentity
