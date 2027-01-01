import SK359Measure
import SK358End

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
set_option maxHeartbeats 1500000
variable {M k r j Z : ℕ} {I J : Type} {X u v : ℝ} (T : Slots E M) (g : Aut E)


open Global366.SymStep Global366.RealLocal
variable [Fintype I] [Fintype J]

omit [IsGalois ℚ E] in
theorem fit359 {B m : ℕ} {H η A : ℝ} (W : Batch T I J (copies r)) (hk : 0 < k) (hr : 0 < r)
    (hc : 1 ≤ Fintype.card (Incoming I J k)) (hX : 192 ≤ X)
    (F : W.Layout hk X x y n) (Q : layout345 W hk X x y n)
    (U : Remaining I J k → Remaining I J k → Prop)
    (w : Remaining I J k → Remaining I J k → ℕ)
    (h₀ : Q.old = mix354 U w ∘ F.old)
    (hw : ∀ b i, w b i ≤ B)
    (ha : 1 + (Fintype.card (Remaining I J k):ℝ) * (B:ℝ) ≤ A * (n:ℝ)^2)
    (hp : let Y := W.sheet hk
          let f := W.scalar k X
          let f' := fun l : Remaining I J k => sorted343 T W l X
          ∀ g (τ : E →ₐ[ℚ] ℂ) u, 0 < u → ∀ b < univ.sup (fun i => Y.sourceOrders X i g u),
          ∀ (e : Pairing (fun i => Y.sourceOrders X i g u) (finalOrders f n g u) (b+1))
            (e' : Pairing (fun i => Y.sourceOrders X i g u) (finalOrders f' n g u) (b+1)),
          ‖τ (rawDet F.old x y F.c F.d g _ _ _ e)‖ ≤
            ‖τ (rawDet Q.old x y Q.c Q.d g _ _ _ e')‖)
    (hf : fit348 (W.made (x:=x) (y:=y) (n:=n) hk hr hc hX F) H m η) :
    fit348 (make345 (x:=x) (y:=y) (n:=n) W hk hr hc hX Q) (A * H) (m+2) η := by
  let D := W.made (x:=x) (y:=y) (n:=n) hk hr hc hX F
  let D' := make345 (x:=x) (y:=y) (n:=n) W hk hr hc hX Q
  have hF : D.flag.c = F.c ∧ D.flag.d = F.d ∧ D.flag.old = F.old :=
    Census.cast_plan n ((W.sheet hk).count X) F
  have hQ : D'.flag.c = Q.c ∧ D'.flag.d = Q.d ∧ D'.flag.old = Q.old :=
    Census.cast_plan n ((W.sheet hk).count X) Q
  have he : D'.flag.old = mix354 U w ∘ D.flag.old :=
    hQ.2.2.trans (h₀.trans (congrArg (fun t => mix354 U w ∘ t) hF.2.2.symm))
  have em : D'.marked = (W.sheet hk).matrix X := rfl
  have en : D.marked = (W.sheet hk).matrix X := rfl
  have ea : D'.mesh = Batch.meshAt T X hX := rfl
  have eb : D.mesh = Batch.meshAt T X hX := rfl
  have ec : D.scalar = W.scalar k X := rfl
  have ed : D'.scalar = (fun l => sorted343 T W l X) := rfl
  have hm := measure359 D D' F Q (em.trans en.symm) (ea.trans eb.symm)
    ((W.sheet hk).count X) ec ed hF hQ hp
  exact ⟨hm.trans hf.1,fun τ => scale358 U w τ D D' hw he ha (hf.2 τ)⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fit359
