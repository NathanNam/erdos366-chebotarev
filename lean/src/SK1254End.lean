import SK1253End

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


open Finset WindowPrice Asymptotic ScaledModel ProbeCalculus.Internal.Ctx
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 7200000
set_option maxRecDepth 46000

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {n : ℕ} {A : Fin n → Test1162 K} {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (M : ScaledModel v κ) (t : Fin n → ℝ)

abbrev sample1254 := ∀ i, (pp i).X

def sheets1254 : ProbeCalculus.Internal.Ctx M.series (fun _ => sample1254 pp) where
  A _ := pageEnv1195 pp
  b k := ∑ i, ((Body.view (M.series.lab k) (view1180 (pp i).taps)).shift
    (up (t i))).comap (fun x => x i)
  sep := .of_forall fun k => Body.sep_pi
    (Y:=fun i => (pp i).X)
    (b:=fun i => (Body.view (M.series.lab k) (view1180 (pp i).taps)).shift (up (t i)))
    fun i => (Body.sep_view (sep1180 (pp i).taps)).shift _

theorem sheetAt1254 (i : Fin n) :
    (sheets1254 pp M t).At (fun _ => up (t i)) (fun _ x => x i) := by
  refine at_body (.of_forall fun k => ?_)
  have hz : Body.view (M.series.lab k) (view1180 (pp i).taps) +
      Body.tap (M.series.lab k) 0 id = Body.view (M.series.lab k) (view1180 (pp i).taps) := by
    rw [Body.tap,← Body.view_sup,sup_eq_left.mpr (zero1180 (pp i).taps).copy_le]
  have he := congrArg (fun b : Body (M.series.lab k) (pp i).X =>
    (b.shift (up (t i))).comap (fun x : sample1254 pp => x i)) hz
  simp only [Body.add_shift,Body.shift_tap,zero_add,Body.comap_add,Body.comap_tap,
    Function.id_comp] at he
  dsimp only [sheets1254]
  rw [← sum_erase_add _ _ (mem_univ i),add_assoc,he]

theorem assigned1254 (ht : ∀ i, 0 ≤ t i) :
    (sheets1254 pp M t).Assigns (fun _ => pageEnv1195 pp) (fun _ => id) := by
  refine ⟨.of_forall fun _ => Env.local_id,?_⟩
  refine (ProbeCalculus.Internal.Ctx.at_pi (X:=fun i _ => (pp i).X)).mpr fun i => ?_
  exact (sheetAt1254 pp M t i).cool (.of_forall fun _ _ => by simp [ht i])


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sample1254
#print axioms Erdos366.Skeleton.Neutral.sheets1254
#print axioms Erdos366.Skeleton.Neutral.sheetAt1254
#print axioms Erdos366.Skeleton.Neutral.assigned1254
