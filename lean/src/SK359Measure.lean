import SK348Price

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
set_option maxHeartbeats 3900000
variable {M k r j Z : ℕ} {I J : Type} {X u v : ℝ} (T : Slots E M) (g : Aut E)


omit [IsGalois ℚ E] in
theorem measure359 (D Q : Inputs x y P S L n)
    {q : P → Prof E} {f f' : S → Prof E} (F : Plan x y n q f) (G : Plan x y n q f')
    (hm : Q.marked = D.marked) (he : Q.mesh = D.mesh)
    (hd : counts D.marked = q) (hs : D.scalar = f) (hs' : Q.scalar = f')
    (hF : D.flag.c = F.c ∧ D.flag.d = F.d ∧ D.flag.old = F.old)
    (hG : Q.flag.c = G.c ∧ Q.flag.d = G.d ∧ Q.flag.old = G.old)
    (h : ∀ g (τ : E →ₐ[ℚ] ℂ) u, 0 < u → ∀ b < univ.sup (fun i => q i g u),
      ∀ (a : Pairing (fun i => q i g u) (finalOrders f n g u) (b+1))
        (a' : Pairing (fun i => q i g u) (finalOrders f' n g u) (b+1)),
      ‖τ (rawDet F.old x y F.c F.d g _ _ _ a)‖ ≤
        ‖τ (rawDet G.old x y G.c G.d g _ _ _ a')‖) :
    Q.defect ≤ D.defect := by
  subst q f f'
  apply mono348 D Q hm he
  intro p i hi b hb τ
  let u := D.mesh.z i
  have hu := D.left_pos i hi
  unfold Inputs.inputDet
  rw [hF.1,hF.2.1,hF.2.2,hG.1,hG.2.1,hG.2.2]
  generalize Q.pair p _ hu _ (Nat.succ_pos b) = a
  revert a
  rw [hm]
  exact fun a => h p τ u hu b hb (D.pair p _ hu _ (Nat.succ_pos b)) a


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.measure359
