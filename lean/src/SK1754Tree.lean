import SK1754Arc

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


open Real Erdos366.QuotientTerm Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate (radius)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
variable {η a b D : ℝ}

def arcGood1754 (a D x : ℝ) (I : Sector) : Prop :=
  -x ≤ arctan I.lo ∧ arctan I.hi ≤ x ∧
  (1-D)*(2*a) ≤ arctan I.hi - arctan I.lo

theorem child1754 {I J : Sector} {x z : ℝ}
    (hη : 0 < η) (h : η ≤ 1) (hz : |z| = η) (cut : Child η z I J)
    (hs : D ≤ 1) (hl : 2*η ≤ D) (bnd : arcGood1754 (η^2/2) D x I) :
    arcGood1754 (η^2/2) D (x+2*η) J := by
  have he : η^2/2 ≤ η := by nlinarith
  have hz' : |z| ≤ η := hz.le
  obtain ⟨hz₀,hz₁⟩ := abs_le.mp hz'
  have hm := arctan_mono I.lt.le
  have lo : -(2*η) ≤ arctan (z-η^2/2) := by
    exact (abs_le.mp (abs_arctan_le_abs.trans
      (show |z-η^2/2| ≤ 2*η from abs_le.mpr ⟨by linarith,by nlinarith⟩))).1
  have hi : arctan (z+η^2/2) ≤ 2*η := by
    exact (abs_le.mp (abs_arctan_le_abs.trans
      (show |z+η^2/2| ≤ 2*η from abs_le.mpr ⟨by nlinarith,by linarith⟩))).2
  have diff := arc1754 (a:=z-η^2/2) (b:=z+η^2/2) (by linarith) (by linarith)
    (by nlinarith) hs
  unfold arcGood1754
  rw [cut.1,cut.2]
  exact ⟨by linarith [bnd.1],by linarith [bnd.2.1],by linarith only [diff]⟩

theorem branches1754 {β : Type} {t u : Tree β Unit} {x : ℝ} {I : Sector}
    (hη : 0 < η) (h : η ≤ 1) (hs : D ≤ 1) (hl : 2*η ≤ D)
    (cen : Centered (η^2/2) I) (m : Matches η t u)
    (start : arcGood1754 (η^2/2) D x (rootSector u))
    (room : x+2*η*(depth t:ℝ) ≤ D) :
    Leaves (fun J _ => (1-D)^2 * I.mass ≤ J.mass) u := by
  induction t generalizing u x with
  | leaf =>
    cases u with
    | node => contradiction
    | leaf J =>
      have l : x ≤ D := by simpa [depth] using room
      exact area1754 I J cen (by positivity) hs
        ((neg_le_neg l).trans start.1) (start.2.1.trans l) start.2.2
  | node _ _ t₁ t₂ ih₁ ih₂ =>
    cases u with
    | leaf => contradiction
    | node _ _ u₁ u₂ =>
      rw [depth,Nat.cast_add,Nat.cast_one] at room
      have size (n : ℕ) (hn : n ≤ max (depth t₁) (depth t₂)) :
          x+2*η+2*η*(n:ℝ) ≤ D := by
        have hne : (n:ℝ) ≤ (max (depth t₁) (depth t₂):ℕ) := by exact_mod_cast hn
        nlinarith only [room,mul_le_mul_of_nonneg_left hne hη.le]
      exact ⟨ih₁ m.2.2.1 (child1754 hη h (by rw [abs_neg,abs_of_pos hη]) m.1 hs hl start)
          (size _ (le_max_left _ _)),
        ih₂ m.2.2.2 (child1754 hη h (abs_of_pos hη) m.2.1 hs hl start)
          (size _ (le_max_right _ _))⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.arcGood1754
#print axioms Erdos366.Skeleton.Neutral.child1754
#print axioms Erdos366.Skeleton.Neutral.branches1754
