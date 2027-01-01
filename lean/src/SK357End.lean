import SK357Panel
import SK356End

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
set_option maxHeartbeats 4200000
variable {M k r j Z : ℕ} {I J : Type} {X u v : ℝ} (T : Slots E M) (g : Aut E)

open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
local notation "U[" n "," j "," k "]" => Remaining (Supply T n j) (Move E n j) k
local notation "P[" n "," j "," k "]" => Incoming (Supply T n j) (Move E n j) k

variable (hk : 0 < k) (X : ℝ)
local notation "W[" n "," j "]" => fixedBatch T n j

omit [IsGalois ℚ E] in
theorem actual357 (hn : 0 < n)
    (F : (W[n,j]).Layout hk X x y n) :
    let W := W[n,j]
    let Y := W.sheet hk
    let f := W.scalar k X
    let f' := fun l : U[n,j,k] => sorted343 T W l X
    ∃ w : U[n,j,k] → U[n,j,k] → ℕ, (∀ b i, w b i ≤ 2 * rate353 E M * n) ∧
      ∀ g (τ : E →ₐ[ℚ] ℂ) u, 0 < u → ∀ b < univ.sup (fun i => Y.sourceOrders X i g u),
      ∀ (e : Pairing (fun i => Y.sourceOrders X i g u) (finalOrders f n g u) (b+1))
        (e' : Pairing (fun i => Y.sourceOrders X i g u) (finalOrders f' n g u) (b+1)),
      ‖τ (rawDet F.old x y F.c F.d g _ _ _ e)‖ ≤
        ‖τ (rawDet (mix354 (allowed357 T) w ∘ F.old) x y F.c F.d g _ _ _ e')‖ := by
  intro W Y f f'
  let r := flip357 T n j k
  let e : pairs356 T Y f X := fun g u hu b hb => (F.rows.basis g u hu b hb).reindex
  let e' : pairs356 T Y f' X := fun g u hu b hb =>
    (active355 (r g) b (final356 g f f' (r g) (fun s => permute357 T g s X u) n)).trans
      (e g u hu b hb)
  obtain ⟨w,hw,hm⟩ := entire356 T Y (allowed357 T) F.old x y F.c F.d f f'
    (fun s => W.site s.1) (fun s => W.job s.1) (fun s => pull343 (W.job s.1) (anchor343 T))
    (fun s => s.2) hn (fun s => W.site_label s.1) e e' (fun _ => rfl) (fun _ => rfl)
    r (fun p a => ⟨p,rfl⟩) (fun p u a => permute357 T p a X u)
  refine ⟨w,hw,?_⟩
  intro p τ u hu b hb a a'
  have hh := hm p τ u hu b hb
  simp only [norm353, dite_eq_left (show 0 < u ∧ 0 < b+1 from ⟨hu,Nat.succ_pos _⟩)] at hh
  exact le_trans (raw352 p F.old x y F.c F.d τ rfl rfl a (e p u hu _ (Nat.succ_pos _))).le
    (hh.trans (raw352 p _ x y F.c F.d τ rfl rfl (e' p u hu _ (Nat.succ_pos _)) a').le)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.actual357
