import SK1180End
import SK1165End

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


open Finset WindowPrice Asymptotic
open scoped BigOperators
attribute [local instance] Tap1162.fy Tap1162.gy Test1162.fx Test1162.nx
set_option maxHeartbeats 13000000
set_option maxRecDepth 97000
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  (T : Test1162 K) (a : ℝ)

def first1181 (ts : List (Plane × (T.X → T.X))) : List (Full1180 T.X) :=
  ts.map fun t => ⟨T.X, t.1 - up a,t.2⟩

theorem initial1181 {ι : Type} {u : Ultrafilter ι} (L : Series u)
    (ts : List (Plane × (T.X → T.X))) :
    join1180 L (env1162 T) (first1181 T a ts) =
    (ts.map fun t => (Read.tap (t.1 - up a) (Y := fun _ => T.X)
      (fun _ => t.2) : Read L (fun _ => env1162 T))).toFinset.sup id := by
  induction ts with
  | nil => simp [first1181,join1180]
  | cons s ts ih =>
    simp [first1181,join1180] at ih ⊢
    rw [ih]

theorem append1181 {Z : Type} [Fintype Z] [Nonempty Z] {ι : Type} {u : Ultrafilter ι}
    (L : Series u) (B : Env Z) (p q : List (Full1180 Z)) :
    join1180 L B (p ++ q) = join1180 L B p ⊔ join1180 L B q := by
  induction p with
  | nil => simp [join1180]
  | cons s t ih => simp [join1180,ih,sup_assoc]

def wins1181 (L : ScaledModel v κ) (δ : Fin T.m → ℝ) :
    Read L.series (fun _ => env1162 T) :=
  univ.sup fun i => (T.w i).read L (T.band i) (T.h i - a)
      ((T.w i).slope v κ + δ i)

theorem windows1181 (L : ScaledModel v κ) (δ : Fin T.m → ℝ)
    {Z : Type} [Fintype Z] [Nonempty Z] {D : Env Z} {p : Z → T.X}
    (hp : D.Local (env1162 T) p) :
    ((wins1181 T a L δ).comap (fun _ => p) : Read L.series (fun _ => D)) =
      univ.sup fun i => ((T.w i).pull hp).read L (T.band i) (T.h i - a)
        ((T.w i).slope v κ + δ i) := by
  refine (Read.comap_finset_sup (L:=L.series) (A:=fun _ => env1162 T)
    (B:=fun _ => D) (f:=fun _ => p) (.of_forall fun _ => hp) univ
    (fun i => (T.w i).read L (T.band i) (T.h i - a) ((T.w i).slope v κ + δ i))).trans ?_
  exact Finset.sup_congr rfl fun i _ => (Win.read_pull L hp (T.w i) _ _ _).symm

theorem test1181 :
    ∃ (Z : Type) (fz : Fintype Z) (nz : Nonempty Z) (D : Env Z) (p : Z → T.X)
      (t : List (Full1180 Z)),
      letI := fz
      letI := nz
      D.Local (env1162 T) p ∧
      (∀ q : T.X → ℝ, (𝔼 z, q (p z)) = 𝔼 x, q x) ∧
      (view1180 t).Separates ∧
      ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (δ : Fin T.m → ℝ),
        st ((join1180 L.series D t) ⊔
          ((wins1181 T a L δ).comap (fun _ => p) : Read L.series (fun _ => D))).cost =
          value1162 L T a δ + seed1180 a (A:=env1162 T) T.taps := by
  obtain ⟨Z,fz,nz,D,p,t,hp,hu,ht⟩ := convert1180 (A:=env1162 T) a T.taps
  let _ := fz
  have : Nonempty Z := nz
  let o := first1181 T a T.body
  let u := o.map (pull1180 p) ++ t
  refine ⟨Z,fz,nz,D,p,u,hp,hu,sep1180 u,?_⟩
  intro v κ L δ
  let r := join1180 L.series (env1162 T) o
  let q := wins1181 T a L δ
  have h₁ : ∀ᶠ _ in L.U.toFilter, D.Local (env1162 T) p := .of_forall fun _ => hp
  have h := ht (r ⊔ q)
  rw [Read.comap_sup h₁] at h
  have he : r ⊔ q ⊔ marked1180 L.series a (A:=env1162 T) T.taps =
      reading1165 L T a δ := by
    rw [sup_right_comm]
    dsimp only [r,o]
    rw [initial1181]
    rfl
  rw [he,sup_right_comm] at h
  unfold u
  rw [append1181,← comap1180 hp]
  change st (((r.comap (fun _ => p) : Read L.series (fun _ => D)) ⊔ join1180 L.series D t) ⊔
    ((q.comap (fun _ => p)) : Read L.series (fun _ => D))).cost = _
  rw [h,map_add,st_const]
  rfl

structure Page1181 (T : Test1162 K) (a : ℝ) where
  X : Type
  [fx : Fintype X]
  [nx : Nonempty X]
  env : Env X
  pr : X → T.X
  taps : List (Full1180 X)
  localMap : env.Local (env1162 T) pr
  uniform : ∀ q : T.X → ℝ, (𝔼 z, q (pr z)) = 𝔼 x, q x
  allPrices : ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (δ : Fin T.m → ℝ),
    st ((join1180 L.series env taps) ⊔
      ((wins1181 T a L δ).comap (fun _ => pr) : Read L.series (fun _ => env))).cost =
        value1162 L T a δ + seed1180 a (A:=env1162 T) T.taps

attribute [local instance] Page1181.fx Page1181.nx

theorem page1181 : Nonempty (Page1181 T a) := by
  obtain ⟨Z,fz,nz,D,p,t,hp,hu,_,ht⟩ := test1181 T a
  let _ := fz
  have : Nonempty Z := nz
  exact ⟨{ X := Z, env := D, pr := p, taps := t, localMap := hp, uniform := hu, allPrices := ht }⟩

variable {ι : Type} [Fintype ι] (Ts : ι → Test1162 K) (pp : ∀ i, Page1181 (Ts i) a)

def rawPrice1181 (L : ScaledModel v κ) (δ : ∀ i, Fin (Ts i).m → ℝ) :=
  st (Read.pi (fun i =>
    join1180 L.series (pp i).env (pp i).taps ⊔
    ((wins1181 (Ts i) a L (δ i)).comap (fun _ => (pp i).pr) :
      Read L.series (fun _ => (pp i).env)))).cost

theorem total1181 (L : ScaledModel v κ) (δ : ∀ i, Fin (Ts i).m → ℝ) :
    rawPrice1181 a Ts pp L δ = (∑ i, value1162 L (Ts i) a (δ i)) +
      ∑ i, seed1180 a (A:=env1162 (Ts i)) (Ts i).taps := by
  rw [rawPrice1181,Read.pi_cost,map_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => (pp i).allPrices L (δ i)

theorem difference1181 {w : FinPlace K} {κ' : ℝ} (L : ScaledModel v κ)
    (M : ScaledModel w κ') (δ ε : ∀ i, Fin (Ts i).m → ℝ) :
    rawPrice1181 a Ts pp L δ - rawPrice1181 a Ts pp M ε =
      ∑ i, (value1162 L (Ts i) a (δ i) - value1162 M (Ts i) a (ε i)) := by
  rw [total1181,total1181,add_sub_add_right_eq_sub,sum_sub_distrib]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.first1181
#print axioms Erdos366.Skeleton.Neutral.initial1181
#print axioms Erdos366.Skeleton.Neutral.append1181
#print axioms Erdos366.Skeleton.Neutral.wins1181
#print axioms Erdos366.Skeleton.Neutral.windows1181
#print axioms Erdos366.Skeleton.Neutral.test1181
#print axioms Erdos366.Skeleton.Neutral.Page1181
#print axioms Erdos366.Skeleton.Neutral.page1181
#print axioms Erdos366.Skeleton.Neutral.rawPrice1181
#print axioms Erdos366.Skeleton.Neutral.total1181
#print axioms Erdos366.Skeleton.Neutral.difference1181
