import SK1194End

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


open Finset WindowPrice Profile Asymptotic ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 16000000
set_option maxRecDepth 97000
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (L : ScaledModel v κ) [L.WindowLaws] (S c : ℝ)
    (δ : ∀ u, Fin (A u).m → ℝ)

theorem split1195 {ι : Type} [Fintype ι] {Y : Type*} [SemilatticeSup Y] [OrderBot Y]
    (f g : ι → Y) :
    (univ.sup (fun i => f i ⊔ g i)) = (univ.sup f) ⊔ (univ.sup g) := by
  refine le_antisymm (Finset.sup_le fun i hi => sup_le_sup (Finset.le_sup hi) (Finset.le_sup hi)) ?_
  exact sup_le (Finset.sup_le fun _ h => Finset.le_sup_of_le h le_sup_left)
    (Finset.sup_le fun _ h => Finset.le_sup_of_le h le_sup_right)

abbrev pageEnv1195 := Env.pi fun i => (pp i).env
abbrev project1195 := fun _ : L.ι => fun x : ∀ i, (pp i).X => fun i => (pp i).pr (x i)

def all1195 : Read L.series (fun _ => pageEnv1195 pp) :=
  Read.pi (fun i =>
    (join1180 L.series (pp i).env (pp i).taps).raise (a-(c+((A i).level : ℝ)*S))) ⊔
  ((univ.sup fun s : Ordinary1178 Q =>
      entry1193 L (B:=fun _ => pageEnv1195 pp) (project1195 pp L) S c δ s.1.1 s.1.2) ⊔
    (univ.sup fun i => request1192 L (Q.c i) (B:=fun _ => pageEnv1195 pp)
      (project1195 pp L) S c))

omit [L.WindowLaws] in
theorem pages1195 (hd : ∀ u i, Q.r u i = none → δ u i = 0) :
    all1195 Q pp L S c δ =
    Read.pi (fun i => shifted1194 (pp i) L (δ i) (c+((A i).level : ℝ)*S)) := by
  have hp : ∀ᶠ j in L.U, (pageEnv1195 pp).Local (Env.pi (fun u => env1162 (A u)))
      (project1195 pp L j) := .of_forall fun _ _ _ _ h i => (pp i).localMap (h i)
  unfold all1195
  rw [← joint1193 Q L (B:=fun _ => pageEnv1195 pp) (project1195 pp L) hp S c δ hd]
  rw [Read.pi, Read.pi, ← split1195]
  refine Finset.sup_congr rfl fun i _ => ?_
  have hl : ∀ᶠ _ in L.U.toFilter, (pageEnv1195 pp).Local (pp i).env (fun x => x i) :=
    .of_forall fun _ _ _ _ e => e i
  have hr : ∀ᶠ _ in L.U.toFilter, (pp i).env.Local (env1162 (A i)) (pp i).pr :=
    .of_forall fun _ => (pp i).localMap
  rw [shifted1194,Read.comap_sup hl,Read.comap_comap hr hl]

def extra1195 :=
  ∑ i, (seed1180 a (A:=env1162 (A i)) (A i).taps +
    (pp i).env.drift (up (a-(c+((A i).level : ℝ)*S))))

theorem bill1195 (hd : ∀ u i, Q.r u i = none → δ u i = 0)
    (hc : ∀ i, c + ((A i).level : ℝ)*S ≤ a) :
    st (all1195 Q pp L S c δ).cost =
      (∑ i, value1162 L (A i) a (δ i)) + extra1195 pp S c := by
  rw [pages1195 Q pp L S c δ hd,Read.pi_cost,map_sum,extra1195,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [charge1194 (pp i) L (δ i) (hc i),add_assoc]

theorem cancel1195 {v' : FinPlace K} {κ' : ℝ} (M : ScaledModel v' κ') [M.WindowLaws]
    (δ' : ∀ u, Fin (A u).m → ℝ)
    (hd : ∀ u i, Q.r u i = none → δ u i = 0)
    (hd' : ∀ u i, Q.r u i = none → δ' u i = 0)
    (hc : ∀ i, c + ((A i).level : ℝ)*S ≤ a) :
    st (all1195 Q pp L S c δ).cost - st (all1195 Q pp M S c δ').cost =
    ∑ i, (value1162 L (A i) a (δ i) - value1162 M (A i) a (δ' i)) := by
  rw [bill1195 Q pp L S c δ hd hc,bill1195 Q pp M S c δ' hd' hc,add_sub_add_right_eq_sub,
    sum_sub_distrib]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.split1195
#print axioms Erdos366.Skeleton.Neutral.pageEnv1195
#print axioms Erdos366.Skeleton.Neutral.project1195
#print axioms Erdos366.Skeleton.Neutral.all1195
#print axioms Erdos366.Skeleton.Neutral.pages1195
#print axioms Erdos366.Skeleton.Neutral.extra1195
#print axioms Erdos366.Skeleton.Neutral.bill1195
#print axioms Erdos366.Skeleton.Neutral.cancel1195
