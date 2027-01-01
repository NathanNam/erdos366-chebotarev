import SK352Stamp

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
set_option maxHeartbeats 1200000
variable {M k r j Z : ℕ} {I J : Type} {X u v : ℝ} (T : Slots E M) (g : Aut E)

omit [IsGalois ℚ E] [Fintype P] in
theorem raw352 (L : P → Coord n S → E) (x y c d : E) (τ : E →ₐ[ℚ] ℂ)
    {q q' : P → ℕ} {o o' : Coord n S → ℕ} {b : ℕ}
    (hq : q = q') (ho : o = o') (a : Pairing q o b) (a' : Pairing q' o' b) :
    ‖τ (rawDet L x y c d g q o b a)‖ = ‖τ (rawDet L x y c d g q' o' b a')‖ := by
  subst q' o'
  unfold rawDet genericDet
  rcases minor_sign (atLevel q L b) (fun j => readAt x y c d g j.val) a a' with h|h <;> simp [h]

omit [IsGalois ℚ E] [Fintype S] in
theorem output352 (he : stamp352 T g X u = stamp352 T g X v)
    (f : S → Prof E) (h : ∀ i, f i g u = f i g v) (n : ℕ) :
    finalOrders f n g u = finalOrders f n g v := by
  have h₁ : orderAt (1/u) = orderAt (1/v) :=
    congrArg Fin.val (congrArg Prod.fst (congrArg Prod.snd he))
  have h₂ : (Trace.cut 192 u).toNat = (Trace.cut 192 v).toNat :=
    congrArg Fin.val (congrArg Prod.snd (congrArg Prod.snd he))
  funext i
  cases i with
  | inl i => simp only [finalOrders,Sum.elim_inl,h₁,h₂]
  | inr i => exact h i

omit [IsGalois ℚ E] [Fintype P] in
theorem compress352
    (he : stamp352 T g X u = stamp352 T g X v)
    (Y : Sheet T P r) (A : S → Station E M) (hA : ∀ s, (A s).T = T)
    (R : S → Request E Z) (l : S → Line k) (L : P → Coord n S → E)
    (x y c d : E) (τ : E →ₐ[ℚ] ℂ) (b : ℕ) :
    let q := fun w i => Y.sourceOrders X i g w
    let o := finalOrders (fun s => (A s).rows (R s) k (l s) X) n g
    ∀ (a : Pairing (q u) (o u) b) (a' : Pairing (q v) (o v) b),
      ‖τ (rawDet L x y c d g (q u) (o u) b a)‖ =
      ‖τ (rawDet L x y c d g (q v) (o v) b a')‖ := by
  intro q o a a'
  refine raw352 g L x y c d τ (funext (sheet352 T g he Y)) ?_ a a'
  exact output352 T g he (fun s => (A s).rows (R s) k (l s) X)
    (fun s => rows352 T g he _ (hA s) (R s) (l s)) n


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.raw352
#print axioms Erdos366.Skeleton.Neutral.output352
#print axioms Erdos366.Skeleton.Neutral.compress352
