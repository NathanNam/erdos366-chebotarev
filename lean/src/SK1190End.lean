import SK1189End
import SK1182End
import SK1181End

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

attribute [local instance] Page1181.fx Page1181.nx

def starts1190 (p : Page1181 T a) : Prop :=
  ∃ t, p.taps = (first1181 T a T.body).map (pull1180 p.pr) ++ t

theorem choose1190 : ∃ p : Page1181 T a, starts1190 T a p := by
  obtain ⟨Z,fz,nz,D,p,t,hp,hu,ht⟩ := convert1180 (A:=env1162 T) a T.taps
  let _ := fz
  have : Nonempty Z := nz
  let o := first1181 T a T.body
  let u := o.map (pull1180 p) ++ t
  refine ⟨{ X := Z, env := D, pr := p, taps := u, localMap := hp, uniform := hu, allPrices := ?_ },t,rfl⟩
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


open OAI.NumberTheory.Transcendence.Tensor
variable {Y Z : Type} [Finite Y] [Finite Z]

theorem split1190 (L : PriceModel) (p : Z → T.X) (r : Y → Z) (w : Plane)
    (t : List (Full1180 Z)) (b : List (Plane × (T.X → T.X))) :
    ((Body.view L (view1180 ((first1181 T a b).map (pull1180 p) ++ t))).shift
        (up a - w)).comap r =
    (b.map (fun d => Body.tap L (d.1 - w) (fun x => d.2 (p (r x))))).sum +
      ((Body.view L (view1180 t)).shift (up a - w)).comap r := by
  induction b with
  | nil => simp [first1181]
  | cons s b ih =>
    have e : s.1 - up a + (up a - w) = s.1 - w := by abel
    simp only [first1181,List.map_cons,List.cons_append,view1180,Body.view_sup,
      List.sum_cons,Body.add_shift,Body.comap_add] at ih ⊢
    rw [ih,add_assoc]
    refine congrArg (· + _) ?_
    change ((Body.tap L (s.1-up a) (s.2 ∘ p)).shift (up a - w)).comap r = _
    rw [Body.shift_tap,Body.comap_tap,e]
    rfl

variable {n : ℕ} {A : Fin n → Test1162 K} (pp : ∀ i, Page1181 (A i) a)
    (S : ℝ) (L : ScaledModel v κ)
    {U : L.ι → Type} [∀ j, Finite (U j)] [∀ j, Nonempty (U j)]
    (Δ : ∀ m, ProbeCalculus.Internal.Ctx (L.lab m).series (fun z => U (m,z)))
    (r : ∀ j, U j → ∀ i, (pp i).X)

def pageBody1190 (j : L.ι) : Body (L.series.lab j) (U j) :=
  ∑ i, ((Body.view (L.series.lab j) (view1180 (pp i).taps)).shift
    (up a - up (((A i).level : ℝ)*S))).comap (fun x => r j x i)

theorem extends1190 (h : ∀ i, starts1190 (A i) a (pp i))
    (hr : ∀ᶠ m in L.u, ∀ᶠ j in LocalModel.U L.B,
      ((Δ m).A j).Local (Env.pi (fun i => (pp i).env)) (r (m,j)) ∧
      ∃ b, (Δ m).b j = pageBody1190 a pp S L r (m,j) + b) :
    extends1162 L S Δ A (fun j x i => (pp i).pr (r j x i)) := by
  choose t ht using h
  filter_upwards [hr] with m hm
  filter_upwards [hm] with j hj
  obtain ⟨hp,b,hb⟩ := hj
  refine ⟨fun _ _ _ e i => (pp i).localMap (hp e i),?_⟩
  unfold pageBody1190 at hb
  simp only [ht,split1190,sum_add_distrib,add_assoc] at hb
  exact ⟨_,hb⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.starts1190
#print axioms Erdos366.Skeleton.Neutral.choose1190
#print axioms Erdos366.Skeleton.Neutral.split1190
#print axioms Erdos366.Skeleton.Neutral.pageBody1190
#print axioms Erdos366.Skeleton.Neutral.extends1190
