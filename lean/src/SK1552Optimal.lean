import SK1530End
import SK1501Coeff
import BU78Bound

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


open Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange
open Erdos366.ShadowField Erdos366.FiniteShadow Erdos366.PacketFamily
open Erdos366.RawPacket Erdos366.ShadowHeight
open Real Module

variable {X : Type} {A : Env X} {tag : L → Sector} {t : Tree L Unit}
  (D : Erdos366.TwoCuts.Leaves E G tag A)

def capSet1552 (l : L) : Set ℝ :=
  {r | 0 ≤ r ∧ ∀ b : ↥(D.L l), ∀ j (σ : E →+* ℂ), ‖σ (b.val j)‖ ≤ exp r}

def least1552 (l : L) : ℝ := sInf (capSet1552 D l)

omit [IsGalois ℚ E] in
theorem minimal1552 (l : L) : IsLeast (capSet1552 D l) (least1552 D l) := by
  have h : (capSet1552 D l).Nonempty := ⟨D.a l,D.ha l,D.hl l⟩
  have b : BddBelow (capSet1552 D l) := ⟨0,fun _ hu => hu.1⟩
  refine ⟨⟨le_csInf h (fun _ hu => hu.1),?_⟩,fun _ hu => csInf_le b hu⟩
  intro z i σ
  rcases (norm_nonneg (σ (z.val i))).eq_or_lt with h0 | h0
  · rw [← h0]
    exact (exp_pos _).le
  apply (log_le_iff_le_exp h0).mp
  exact le_csInf h fun _ hu => (log_le_iff_le_exp h0).mpr (hu.2 z i σ)

omit [IsGalois ℚ E] in
theorem tightInputs1552 {K : ℝ} (ck : Control E K) (ht : labels tag t) :
    Inputs A (leaf_map D) (fun l => leafLoss G K + least1552 D l) t := by
  let g := fun l (w : ↥(D.L l)) (ij : Fin (batch G) × Index E) =>
    (frame E).symm ((D.M l).mulVec w.val ij.1) ij.2
  let fl : ∀ l, Fintype ↥(D.L l) := D.fin
  apply replace_inputs D.loc
  refine tagged_inputs ht g fun l => ⟨?_,fun z => ?_⟩
  · have hk := log_nonneg ck.pos.le
    have hg := log_natCast_nonneg G
    have h₀ : 0 ≤ least1552 D l := (minimal1552 D l).1.1
    unfold leafLoss
    positivity
  · rw [show leafLoss G K + least1552 D l =
        (log G)^2 + 1 + (3*(log G)^3 + least1552 D l) + log K by unfold leafLoss; ring]
    exact Erdos366.ShadowField.input ck (D.M l) (D.hm l) z.val ((minimal1552 D l).1.2 z)

omit [Fintype L] in
theorem totalMono1552 {a b : L → ℝ} (h : ∀ l, a l ≤ b l) (t : Tree L Unit) :
    Erdos366.ShadowHeight.total a t ≤ Erdos366.ShadowHeight.total b t := by
  induction t with
  | leaf I l => exact h l
  | node _ _ _ _ hl hr => exact add_le_add hl hr

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.capSet1552
#print axioms Erdos366.Skeleton.Neutral.least1552
#print axioms Erdos366.Skeleton.Neutral.minimal1552
#print axioms Erdos366.Skeleton.Neutral.tightInputs1552
#print axioms Erdos366.Skeleton.Neutral.totalMono1552
