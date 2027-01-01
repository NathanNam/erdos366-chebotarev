import SK1393Lists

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


open Finset WindowPrice Profile Gauss ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 9600000
set_option maxRecDepth 78000
variable {K : Type} [Field K] [NumberField K] {φ : InfinitePlace K → (K →+* ℂ)}
    (T : Test1162 K) (Q : Modes1162 T φ)
    (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K))) (v₀ : FinPlace K)

open Asymptotic
variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

variable {J Y : Type} [Fintype J] {m : ℕ}
    (e : Fin m ≃ (J × Fin T.m) ⊕ Y)
    (g : J → Factor) (j : ℤ) (a : ℝ) (p : Y → Sector) (B : Y → Band)

theorem flat1393 {A H R : Type*} [SemilatticeSup R] [OrderBot R]
    (s : List A) (f : J → A → H) (r : H → R) :
    ((univ.toList.flatMap fun i => s.map (f i)).map r).toFinset.sup id =
      univ.sup fun i => ((s.map fun x => r (f i x)).toFinset.sup id) := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    exact Finset.le_sup_of_le (mem_univ i)
      (Finset.le_sup_of_le (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩)) le_rfl)
  · refine Finset.sup_le fun i _ => Finset.sup_le fun x hx => ?_
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact Finset.le_sup_of_le (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨f i u,List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨u,hu,rfl⟩⟩,rfl⟩)) le_rfl

theorem map1393 {X R R' : Type*} [SemilatticeSup R] [OrderBot R]
    [SemilatticeSup R'] [OrderBot R'] (s : List X) (r : X → R) (q : X → R')
    (b : R → R') (hb : ∀ x, b (r x) = q x) :
    ((s.map r).toFinset.sup b) = ((s.map q).toFinset.sup id) := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    rw [hb]
    exact Finset.le_sup_of_le (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩)) le_rfl
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact Finset.le_sup_of_le (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩)) (hb y).ge


local notation "Pack" => pack1392 T e g j a p B
local notation "A₀" => Rows.env (tree1392 T J)

theorem body1393 :
    bodyRead1393 L Pack 0 =
      univ.sup fun i => ((bodyRead1393 L (scaled1165 T (g i) j) (a / (g i).val)).comap
        (fun _ (x : J → T.X) => x i) : Read L.series (fun _ => A₀)) := by
  unfold bodyRead1393
  erw [flat1393 (R := Read L.series (fun _ => A₀)) T.body (body1392 T g a)]
  apply congrArg (fun f : J → Read L.series (fun _ => A₀) => univ.sup f)
  funext i
  erw [Read.comap_finset_sup (L:=L.series) (A:=fun _ => env1162 T) (B:=fun _ => A₀) (f:=fun _ x => x i) (.of_forall fun _ => projection1392 T i)]
  simp only [scaled1165,List.map_map,Function.comp_def,id_eq]
  symm
  refine map1393 (R:=Read L.series (fun _ => env1162 T)) (R':=Read L.series (fun _ => A₀)) _ _ _ _ (fun t => ?_)
  erw [Read.comap_tap (.of_forall fun _ => projection1392 T i)]
  simp only [body1392,up_zero,sub_zero,div_eq_inv_mul,up_mul,smul_sub]
  exact repeat1393 T L i t.2 _

theorem taps1393 :
    tapRead1393 L Pack 0 =
      univ.sup fun i => ((tapRead1393 L (scaled1165 T (g i) j) (a / (g i).val)).comap
        (fun _ (x : J → T.X) => x i) : Read L.series (fun _ => A₀)) := by
  unfold tapRead1393
  erw [flat1393 (R := Read L.series (fun _ => A₀)) T.taps (tap1392 T g a)]
  apply congrArg (fun f : J → Read L.series (fun _ => A₀) => univ.sup f)
  funext i
  erw [Read.comap_finset_sup (L:=L.series) (A:=fun _ => env1162 T) (B:=fun _ => A₀) (f:=fun _ x => x i) (.of_forall fun _ => projection1392 T i)]
  simp only [scaled1165,List.map_map,Function.comp_def,id_eq]
  symm
  refine map1393 (R:=Read L.series (fun _ => env1162 T)) (R':=Read L.series (fun _ => A₀)) _ _ _ _ (fun t => ?_)
  erw [Read.comap_read (.of_forall fun _ => projection1392 T i) (.of_forall fun _ => t.typed)]
  simp only [tap1392,sub_zero,sub_div]
  rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.flat1393
#print axioms Erdos366.Skeleton.Neutral.map1393
#print axioms Erdos366.Skeleton.Neutral.body1393
#print axioms Erdos366.Skeleton.Neutral.taps1393
