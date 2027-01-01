import SK355End
import SK353End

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station Finset
set_option maxHeartbeats 1800000
variable {M k r j Z : ℕ} {I J : Type} {X u v : ℝ} (T : Slots E M) (g : Aut E)

variable (Y : Sheet T P (dyad (2*n))) (U : S → S → Prop) (L : P → Coord n S → E)
  (x y c z : E) (f f' : S → Prof E)

abbrev pairs356 (Y : Sheet T P (dyad (2*n))) (f : S → Prof E) (X : ℝ) :=
  ∀ (g : Aut E) (u : ℝ), 0 < u → ∀ b, 0 < b →
    Pairing (fun i => Y.sourceOrders X i g u) (finalOrders f n g u) b

def test356 (e : pairs356 T Y f X) (p : Tests353 E M n) : Test354 E n P S where
  g := p.1
  τ := p.2.1
  q i := Y.sourceOrders X i p.1 (freq353 T p.1 X p.2.2.1)
  o := finalOrders f n p.1 (freq353 T p.1 X p.2.2.1)
  b := p.2.2.2.val + 1
  e := e p.1 _ (pos353 T p.1 X p.2.2.1) _ (Nat.succ_pos _)

omit [IsGalois ℚ E] [Fintype P] in
theorem val356 (e : pairs356 T Y f X) (p : Tests353 E M n) :
    let t := test356 T Y f e p
    samples353 T X (norm353 T Y f X L x y c z e) p =
      ‖t.τ (rawDet L x y c z t.g t.q t.o t.b t.e)‖ := by
  intro t
  unfold samples353 norm353
  rw [dite_eq_left (And.intro (pos353 T p.1 X p.2.2.1) (Nat.succ_pos p.2.2.2.val))]
  rfl

omit [IsGalois ℚ E] [Fintype S] in
theorem final356 (r : Equiv.Perm S) (h : ∀ s, f' s g u = f (r s) g u)
    (n : ℕ) (i : Coord n S) :
    finalOrders f' n g u i = finalOrders f n g u (relabel355 r n i) := by
  cases i with
  | inl => rfl
  | inr i => exact h i

omit [IsGalois ℚ E] [Fintype P] in
theorem finite356 (e : pairs356 T Y f X) (e' : pairs356 T Y f' X)
    (r : Aut E → Equiv.Perm S) (hr : ∀ g i, U i (r g i))
    (h : ∀ g u s, f' s g u = f (r g s) g u) :
    ∃ w : S → S → ℕ, (∀ b i, w b i ≤ 2 * rate353 E M * n) ∧
      ∀ p : Tests353 E M n, samples353 T X (norm353 T Y f X L x y c z e) p ≤
        samples353 T X (norm353 T Y f' X (mix354 U w ∘ L) x y c z e') p := by
  let t := test356 T Y f e
  let t' := test356 T Y f' e'
  have he (p : Tests353 E M n) (i : Coord n S) :
      (t' p).o i = (t p).o (relabel355 (r p.1) n i) :=
    final356 p.1 f f' (r p.1) (h p.1 (freq353 T p.1 X p.2.2.1)) n i
  obtain ⟨w,hw,hh⟩ := select355 x y c z U L t' (fun p => r p.1)
    (fun p => hr p.1) (fun p => (t p).o) he (fun p => (t p).e)
  refine ⟨w,fun b i => by simpa only [count353, mul_assoc] using hw b i,?_⟩
  intro p
  rw [val356 T Y L x y c z f e p,val356 T Y _ x y c z f' e' p]
  exact hh p

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pairs356
#print axioms Erdos366.Skeleton.Neutral.test356
#print axioms Erdos366.Skeleton.Neutral.val356
#print axioms Erdos366.Skeleton.Neutral.final356
#print axioms Erdos366.Skeleton.Neutral.finite356
