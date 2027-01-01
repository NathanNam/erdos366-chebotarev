import SK1163Restore
import SK1166Steps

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


open Finset ScaledModel
attribute [local instance] Cone.costs
set_option maxHeartbeats 8200000
set_option maxRecDepth 40000
variable {K D : Type} [Field K] [NumberField K] {v : FinPlace K}
    {κ : ℝ} {M : ScaledModel v κ} {N : ℕ}
    (V : Fin (N+1) → D → M.I → M.B)

/-- Spectral 3733–35. The root factor V₀ is charged in the hinge and
does not appear in the prefix of reduced coefficients. -/
def prefix1166 (i : D) (j : Fin (N+1)) : ∀ k, M.R k :=
  Fin.induction (motive := fun _ => ∀ k, M.R k) (fun _ => 1)
    (fun b u k => u k * M.red k (V b.succ i k.1)) j

theorem prefixZero1166 (i : D) :
    prefix1166 (M:=M) V i 0 = fun _ => 1 := by
  rfl

theorem prefixSucc1166 (i : D) (j : Fin N) :
    prefix1166 (M:=M) V i j.succ =
      fun k => prefix1166 (M:=M) V i j.castSucc k * M.red k (V j.succ i k.1) := by
  rw [prefix1166, Fin.induction_succ]
  rfl

theorem prefixVal1166 (i : D) (s d : Fin (N+1) → ℝ)
    (h₀ : s 0 = 0) (hstep : ∀ j : Fin N, s j.succ = s j.castSucc + d j.succ)
    (hu : ∀ j : Fin N, M.Val (fun k => M.red k (V j.succ i k.1)) (d j.succ))
    (j : Fin (N+1)) : M.Val (prefix1166 (M:=M) V i j) (s j) := by
  induction j using Fin.induction with
  | zero => rw [h₀,prefixZero1166]; exact M.val_one
  | succ j ih => rw [hstep,prefixSucc1166]; exact ih.mul (hu j)

theorem prefixTilt1166 (i : D) (d : Fin (N+1) → ℝ)
    (hu : ∀ j : Fin N, M.Val (fun k => M.red k (V j.succ i k.1)) (d j.succ))
    (j : Fin (N+1)) : M.Val (prefix1166 (M:=M) V i j) (tilt1166 d j) :=
  prefixVal1166 (M:=M) V i (tilt1166 d) d (zero1166 d) (succ1166 d) hu j

theorem telescope1166 {R : Type} [AddCommMonoid R] [IsCancelAdd R]
    (a w : Fin (N+1) → R) (x : Fin N → R)
    (hlast : a (Fin.last N) = w (Fin.last N))
    (h : ∀ j : Fin N, a j.castSucc = x j + w j.castSucc + a j.succ) :
    a 0 = (∑ j, x j) + ∑ j, w j := by
  have he := (Fin.sum_univ_succ a).symm.trans (Fin.sum_univ_castSucc a)
  simp only [h,hlast,sum_add_distrib] at he
  apply add_right_cancel (b:=∑ j : Fin N, a j.succ)
  rw [he,Fin.sum_univ_castSucc w]
  ac_rfl

variable [Fintype D] [DecidableEq D] {X : M.ι → Type}
  (x : Fin N → D → ∀ k, X k → M.R k)
  (w : Fin (N+1) → D → ∀ k, X k → M.R k)

/-- Exact expansion of the diagonal recursion, including the noise
at the terminal edge. There is no approximation or limit here. -/
theorem unroll1166 (i : D) (k : M.ι) (z : X k) :
    chain975 (L:=M) (fun j i k z => x j i k z + w j.castSucc i k z)
      (w (Fin.last N)) (fun j m => Matrix.diagonal (fun i => V j.succ i m)) 0 i k z =
      (∑ j : Fin N, prefix1166 (M:=M) V i j.castSucc k * x j i k z) +
      ∑ j : Fin (N+1), prefix1166 (M:=M) V i j k * w j i k z := by
  let y := chain975 (L:=M) (fun j i k z => x j i k z + w j.castSucc i k z)
      (w (Fin.last N)) (fun j m => Matrix.diagonal (fun i => V j.succ i m))
  let a := fun j => prefix1166 (M:=M) V i j k * y j i k z
  have hinit : a 0 = y 0 i k z := by simp only [a,prefixZero1166,one_mul]
  refine hinit.symm.trans (telescope1166 a (fun j => prefix1166 (M:=M) V i j k * w j i k z)
    (fun j : Fin N => prefix1166 (M:=M) V i j.castSucc k * x j i k z) ?_ ?_)
  · unfold a y
    rw [terminal975]
  intro j
  have he : y j.castSucc i k z = x j i k z + w j.castSucc i k z +
      M.red k (V j.succ i k.1) * y j.succ i k z := by
    unfold y
    rw [recurse975,Finset.sum_eq_single i]
    · rw [Matrix.diagonal_apply_eq]
    · intro b _ hne
      have hzero : M.red k 0 = 0 := (M.lab k.1).red_zero k.2
      rw [Matrix.diagonal_apply_ne (fun i => V j.succ i k.1) hne.symm,hzero,zero_mul]
    · intro hn
      exact (hn (mem_univ i)).elim
  unfold a
  rw [he,prefixSucc1166,mul_add,mul_add,mul_assoc]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prefix1166
#print axioms Erdos366.Skeleton.Neutral.prefixZero1166
#print axioms Erdos366.Skeleton.Neutral.prefixSucc1166
#print axioms Erdos366.Skeleton.Neutral.prefixVal1166
#print axioms Erdos366.Skeleton.Neutral.prefixTilt1166
#print axioms Erdos366.Skeleton.Neutral.telescope1166
#print axioms Erdos366.Skeleton.Neutral.unroll1166
