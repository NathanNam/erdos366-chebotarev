import SK1254End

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


def requests1255 :=
  Read.pi (fun i => (join1180 M.series (pp i).env (pp i).taps).raise (t i))

theorem realized1255 (ht : ∀ i, 0 ≤ t i) :
    (requests1255 pp M t).Realizes (sheets1254 pp M t).b := by
  exact Read.realizes_finset_sup (d:=univ) (A:=fun _ => pageEnv1195 pp)
    (R:=fun i => ((join1180 M.series (pp i).env (pp i).taps).raise (t i)).comap
      (fun _ x => x i))
    (b:=fun i k => ((Body.view (M.series.lab k) (view1180 (pp i).taps)).shift
      (up (t i))).comap (fun x => x i))
    (fun i _ => (realize1194 M.series (pp i).env (pp i).taps (ht i)).comap
      (.of_forall fun _ _ _ _ h => h i))

theorem initial1255 (ht : ∀ i, 0 ≤ t i) (W : Read M.series (fun _ => pageEnv1195 pp)) :
    amount1247 (sheets1254 pp M t) (fun _ => id) W = (requests1255 pp M t ⊔ W).cost := by
  let Γ := sheets1254 pp M t
  let T := fun k => Body.tap (M.series.lab k) 0 (id : sample1254 pp → _)
  have hΓ : Γ.Assigns (fun _ => pageEnv1195 pp) (fun _ => id) := assigned1254 pp M t ht
  have hf : Γ.Free T := hΓ.2
  have h : ProbeCalculus.Internal.Read.Realizes
      (L:=M.series) (A:=fun _ => pageEnv1195 pp) (requests1255 pp M t) Γ.b :=
    realized1255 pp M t ht
  let W₀ : ProbeCalculus.Internal.Read M.series (fun _ => pageEnv1195 pp) := W
  have hb := assigns_base M.series (fun _ => pageEnv1195 pp)
  have he : (base M.series (fun _ => pageEnv1195 pp)).more Γ.b = Γ.more T := by
    refine ProbeCalculus.Internal.Ctx.ext rfl (funext fun k => ?_)
    exact add_comm ..
  have hu := h.eval_sup hb W₀
  rw [h hb,price_base,sub_zero] at hu
  simp only [Body.comap_id] at hu
  rw [he,hf.price] at hu
  have hw : (Γ.more T).eval W₀ (fun _ => id) = Γ.eval W₀ (fun _ => id) :=
    hf.charge W₀.rep _
  rw [hw] at hu
  exact hu.symm


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.requests1255
#print axioms Erdos366.Skeleton.Neutral.realized1255
#print axioms Erdos366.Skeleton.Neutral.initial1255
