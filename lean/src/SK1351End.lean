import SK1350End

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


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 710000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (M : ScaledModel v κ) (ι₀ : F →+* M.B)

open OAI.NumberTheory.ExtendedRiemannHypothesis
variable (U : ∀ i, Win K (signal1256 Q i)) (L : Type) 
    (S c off : ℝ)

open Sensor Profile ProbeCalculus.Internal.Ctx

variable [Finite L] [Nonempty L] (p : PriceModel)
    (b : Body p (whole1273 Q pp U L))
    (w : ∀ i, Body p (sample1254 pp × letters1350 Q L i))

def stacked1351 : Body p (space1350 Q pp U L) :=
  (Body.view p (view1273 Q pp U L S 0 off) + b).comap Prod.fst +
  (∑ i, (taps1350 Q L S p i).comap (fun x : space1350 Q pp U L => x.2 i)) +
  ∑ i, (w i).comap (fun x : space1350 Q pp U L => (x.1.1,x.2 i))

def attach1351 : Body p (joint1276 Q pp U L) :=
  ∑ i, (w i).comap (fun x => (x.1.1,fun l => x.2 i l.2 l.1))

omit [Nonempty L] in
theorem bodies1351 :
    Body.view p (fullView1277 Q pp U L S off) +
      (b.comap Prod.fst + attach1351 Q pp U L p w) =
      (stacked1351 Q pp U L S off p b w).comap (reorder1350 Q pp U L) := by
  rw [fullView1277,Body.view_sup,← Body.comap_view,flat1350]
  simp only [stacked1351,attach1351,Body.comap_add,Body.comap_comap,
    Body.comap_sum,Function.comp_def]
  have h {G : Type 1} [AddCommMonoid G] (a b c d : G) :
      a + b + (c+d) = a+c+b+d := by ac_rfl
  exact h (G:=Body p (joint1276 Q pp U L)) _ _ _ _

theorem cost1351 :
    (Body.view p (fullView1277 Q pp U L S off) +
      (b.comap Prod.fst + attach1351 Q pp U L p w)).cost (env1276 Q pp U L) =
      (stacked1351 Q pp U L S off p b w).cost (env1350 Q pp U L) := by
  have hs := (Body.sep_view (L:=p) (separates1277 Q pp U L S off)).add_right
    (b.comap Prod.fst + attach1351 Q pp U L p w)
  have hc := Costs.cost_iso (relations1350 Q pp U L).symm hs
  rw [bodies1351,Body.comap_comap,Equiv.self_comp_symm,Body.comap_id] at hc
  rw [bodies1351]
  exact hc.symm


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.stacked1351
#print axioms Erdos366.Skeleton.Neutral.attach1351
#print axioms Erdos366.Skeleton.Neutral.bodies1351
#print axioms Erdos366.Skeleton.Neutral.cost1351
