import SK350End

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


open Finset Matrix
variable {I B J D : Type} [Fintype I] [Fintype B] [Fintype J] [Fintype D] [DecidableEq D]
set_option maxHeartbeats 1350000

/-- Column coefficients, with one option for a fixed column. -/
def row351 (a : D → Option B) (A : Matrix D D ℂ) (V : D → I → D → ℂ)
    (w : B → I → ℂ) : Matrix D D ℂ :=
  Matrix.of fun i k => (a k).elim (A i k) (fun b => ∑ r, w b r * V k r i)

def ref351 (r : B → I) (b : B) (i : I) : ℂ := if i = r b then 1 else 0

omit [Fintype B] [Fintype D] [DecidableEq D] in
theorem read351 (a : D → Option B) (A : Matrix D D ℂ) (V : D → I → D → ℂ)
    (w : B → I → ℂ) (r : B → I) {b : B} (hw : w b = ref351 r b)
    {k : D} (hk : a k = some b) (i : D) :
    row351 a A V w i k = V k (r b) i := by
  simp [row351,hk,hw,ref351]

omit [Fintype B] [Fintype D] [DecidableEq D] in
theorem diff351 (V : I → D → ℂ) (u : I) (x y : I → ℂ)
    (he : ∀ i, i ≠ u → x i = y i) (i : D) :
    (∑ r, x r * V r i) = (∑ r, y r * V r i) + (x u - y u)*V u i := by
  rw [add_comm,← sub_eq_iff_eq_add,← sum_sub_distrib]
  rw [sum_eq_single u]
  · ring
  · exact fun b _ hb => by rw [he b hb,sub_self]
  · simp

omit [Fintype B] in
theorem slope351 (a : D → Option B) (A : Matrix D D ℂ) (V : D → I → D → ℂ)
    (ha : ∀ k l b, a k = some b → a l = some b → k = l)
    (w : B → I → ℂ) (r : B → I) {b : B} (hw : w b = ref351 r b)
    {k : D} (hk : a k = some b) (x y : I → ℂ) (he : ∀ i, i ≠ r b → x i = y i) :
    (row351 a A V (Function.update w b x)).det -
      (row351 a A V (Function.update w b y)).det =
      (x (r b) - y (r b)) * (row351 a A V w).det := by
  let M := row351 a A V w
  let C := fun (z : I → ℂ) i => ∑ r, z r * V k r i
  have hh (z : I → ℂ) :
      row351 a A V (Function.update w b z) = M.updateCol k (C z) := by
    ext i l
    by_cases h : l = k
    · subst l
      rw [updateCol_self]
      simp only [row351,Matrix.of_apply,hk,Option.elim,Function.update_self,C]
    rw [updateCol_ne h]
    unfold M row351
    rw [Matrix.of_apply,Matrix.of_apply]
    cases hl : a l with
    | none => rfl
    | some c =>
      have hn : c ≠ b := fun e => h (ha l k b (e ▸ hl) hk)
      simp only [Option.elim,Function.update_of_ne hn]
  have he' : C x = C y + (x (r b) - y (r b)) • (fun i => M i k) := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,M,read351 a A V w r hw hk]
    exact diff351 (V k) (r b) x y he i
  rw [hh,hh,he',det_updateCol_add,det_updateCol_smul,updateCol_eq_self,add_sub_cancel_left]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.row351
#print axioms Erdos366.Skeleton.Neutral.ref351
#print axioms Erdos366.Skeleton.Neutral.read351
#print axioms Erdos366.Skeleton.Neutral.diff351
#print axioms Erdos366.Skeleton.Neutral.slope351
