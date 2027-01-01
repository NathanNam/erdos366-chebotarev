import Decay
import AW78Upper

namespace Erdos366.LiteralGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open Erdos366.QuotientTerm Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.SameGate Erdos366.Literal
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
variable {β ι : Type}

/-- Each child carries its own angular midpoint. No accumulation of
an angular error with the depth of the tree is needed. -/
theorem windows {η : ℝ} {t u : Tree β Unit} (m : Matches η t u)
    (j : Window (η^2/2) (rootSector u)) :
    Leaves (fun J _ => Window (η^2/2) J) u := by
  induction t generalizing u with
  | leaf =>
    cases u with
    | leaf => exact j
    | node => contradiction
  | node _ _ _ _ a b =>
    cases u with
    | leaf => contradiction
    | node J _ l r =>
      let θ := (arctan J.lo + arctan J.hi)/2
      exact ⟨a m.2.2.1 ⟨θ,-η,m.1⟩, b m.2.2.2 ⟨θ,η,m.2.1⟩⟩

theorem leaf_mass {G : ℕ} {t u : Tree β Unit}
    (m : Matches (exp (-((log G)^4))) t u) (j : Centered (radius G) (rootSector u)) :
    Leaves (fun J _ => J.mass ≤ (rootSector u).mass) u := by
  have pos : 0 < radius G := by unfold radius; positivity
  have small : radius G < 1 := by
    have h : exp (-((log G)^4)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    unfold radius
    nlinarith [exp_pos (-((log G)^4))]
  have root : Window (radius G) (rootSector u) := by
    refine ⟨0,0,?_,?_⟩ <;> simp [j.1,j.2]
  have aux (r : Tree β Unit) (w : Leaves (fun J _ => Window (radius G) J) r) :
      Leaves (fun J _ => J.mass ≤ (rootSector u).mass) r := by
    induction r with
    | leaf => exact window_mass pos small j w
    | node _ _ _ _ l r => exact ⟨l w.1,r w.2⟩
  exact aux u (windows m root)

variable {A : β → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- The post-matrix image may have fewer elements than the original alphabet. -/
theorem port_log (g : ∀ i, A i → Vec ι) (i : β) :
    log (Set.range (ports g i)).ncard ≤ log (Nat.card (A i)) := by
  have sub : Set.range (ports g i) ⊆ g i '' Set.univ := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x i,Set.mem_univ _,rfl⟩
  have cnt := (Set.ncard_le_ncard sub (Set.finite_univ.image (g i))).trans
    (Set.ncard_image_le (f := g i) Set.finite_univ)
  rw [Set.ncard_univ] at cnt
  have hp : 0 < (Set.range (ports g i)).ncard :=
    Set.ncard_pos (Set.finite_univ.image (g i) |>.subset sub) |>.mpr (Set.range_nonempty _)
  exact log_le_log (by exact_mod_cast hp) (by exact_mod_cast cnt)

theorem mass_budget (g : ∀ i, A i → Vec ι) {O : Sector} {u : Tree β Unit}
    (win : Leaves (fun J _ => J.mass ≤ O.mass) u) :
    weightSum (ports g) u ≤ O.mass *
      Erdos366.ShadowHeight.total (fun i => log (Nat.card (A i))) u := by
  induction u with
  | leaf J i =>
    rw [weightSum,Erdos366.ShadowHeight.total]
    exact (mul_le_mul_of_nonneg_left (port_log g i) J.mass_pos.le).trans
      (mul_le_mul_of_nonneg_right win (log_nonneg
        (by exact_mod_cast (Nat.card_pos : 0 < Nat.card (A i)))))
  | node _ _ _ _ l r =>
    rw [weightSum,Erdos366.ShadowHeight.total,mul_add]
    exact add_le_add (l win.1) (r win.2)

end
end Erdos366.LiteralGate
