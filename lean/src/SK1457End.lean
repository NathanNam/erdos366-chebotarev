import SK1456End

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


open Finset Erdos366.Register
variable {k M N : ℕ}

theorem mono1457 (k M : ℕ) : Monotone (quota1456 k M) := by
  intro i j h
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h) (min_le_min h le_rfl)

abbrev Parts1457 (k M : ℕ) := Σ j, Fin (size1456 k M j)

theorem inside1457 (x : Parts1457 k M) :
    quota1456 k M x.1.val + x.2.val < quota1456 k M (x.1.val+1) := by
  have h := x.2.isLt
  unfold size1456 at h
  omega

def flat1457 (hk : 0 < k) (hM : 0 < M) (x : Parts1457 k M) : Fin k :=
  ⟨quota1456 k M x.1.val + x.2.val, (inside1457 x).trans_le
    ((mono1457 k M (show x.1.val+1 ≤ min M k from x.1.isLt)).trans_eq (top1456 hk hM))⟩

theorem before1457 (hk : 0 < k) (hM : 0 < M) {x y : Parts1457 k M}
    (h : x.1 < y.1) : flat1457 hk hM x < flat1457 hk hM y :=
  Fin.lt_def.mpr ((inside1457 x).trans_le ((mono1457 k M (show x.1.val+1 ≤ y.1.val from h)).trans
    (Nat.le_add_right _ _)))

def blocks1457 (hk : 0 < k) (hM : 0 < M) : Parts1457 k M ≃ Fin k := by
  refine Equiv.ofBijective (flat1457 hk hM)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · intro x y e
    have he : x.1 = y.1 := le_antisymm
      (le_of_not_gt (fun h => (before1457 hk hM (x:=y) (y:=x) h).ne e.symm))
      (le_of_not_gt (fun h => (before1457 hk hM (x:=x) (y:=y) h).ne e))
    rcases x with ⟨i,u⟩
    rcases y with ⟨j,v⟩
    change i = j at he
    subst j
    have hu : u = v := Fin.ext (Nat.add_left_cancel (show quota1456 k M i.val + u.val =
      quota1456 k M i.val + v.val from congrArg Fin.val e))
    subst v
    rfl
  · unfold Parts1457
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    unfold size1456
    rw [Fin.sum_univ_eq_sum_range (fun i => quota1456 k M (i+1) - quota1456 k M i),
      Finset.sum_range_tsub (mono1457 k M),top1456 hk hM]
    simp [quota1456]

def slice1457 (hk : 0 < k) (hM : 0 < M) (s : Spacing.Data k) (j : Fin (min M k)) :
    Spacing.Data (size1456 k M j) where
  a i := s.a (flat1457 hk hM ⟨j,i⟩)
  b i := s.b (flat1457 hk hM ⟨j,i⟩)
  width i := s.width _
  side i := s.side _
  ordered i l h := s.ordered _ _ (by
    change quota1456 k M j.val + i.val + 1 = quota1456 k M j.val + l.val
    omega)

theorem widths1457 (hk : 0 < k) (hM : 0 < M) (s : Spacing.Data k) :
    (∑ j, (slice1457 hk hM s j).r) = s.r := by
  have h := Equiv.sum_comp (blocks1457 hk hM) s.m
  rw [Fintype.sum_sigma] at h
  exact h

theorem apply1457 (hk : 0 < k) (hM : 0 < M) (s : Spacing.Data k)
    (hkN : k ≤ N) (Z : ℝ) (hz : 0 < Z) (j : Fin (min M k)) :
    (slice1457 hk hM s j).result Z ∧
      ((size1456 k M j : ℝ) - 1 ≤ (((N-1)/M : ℕ):ℝ)) :=
  ⟨registered800 ((counts1456 hk hM hkN).1 j) _ Z hz,(real1456 hk hM hkN j).2⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mono1457
#print axioms Erdos366.Skeleton.Neutral.Parts1457
#print axioms Erdos366.Skeleton.Neutral.inside1457
#print axioms Erdos366.Skeleton.Neutral.flat1457
#print axioms Erdos366.Skeleton.Neutral.before1457
#print axioms Erdos366.Skeleton.Neutral.blocks1457
#print axioms Erdos366.Skeleton.Neutral.slice1457
#print axioms Erdos366.Skeleton.Neutral.widths1457
#print axioms Erdos366.Skeleton.Neutral.apply1457
