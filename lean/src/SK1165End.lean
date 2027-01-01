import SK1165Scale
import SK901End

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


open Finset WindowPrice Profile
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
variable {v : FinPlace E} {κ : ℝ} (M : ScaledModel v κ) (T : Test1162 E)


def reading1165 {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ)
    (T : Test1162 E) (a : ℝ) (δ : Fin T.m → ℝ) : Read L.series (fun _ => env1162 T) :=
  let body : Read L.series (fun _ => env1162 T) :=
    (T.body.map fun t => (Read.tap (t.1 - up a) (Y := fun _ => T.X)
      (fun _ => t.2) : Read L.series (fun _ => env1162 T))).toFinset.sup id
  let taps : Read L.series (fun _ => env1162 T) :=
    (T.taps.map fun t => ((Probe.mask (I := t.c.I) (X := fun _ => t.Y)
      t.c.J 0 (up (max 0 (t.h - a)))).read (fun _ => t.f) :
      Read L.series (fun _ => env1162 T))).toFinset.sup id
  let windows : Read L.series (fun _ => env1162 T) :=
    univ.sup fun i => (T.w i).read L (T.band i) (T.h i - a)
      ((T.w i).slope v κ + δ i)
  body ⊔ taps ⊔ windows

omit [IsGalois ℚ E] in
theorem value1165 (a : ℝ) (δ : Fin T.m → ℝ) :
    Asymptotic.st (reading1165 M T a δ).cost = value1162 M T a δ := rfl

omit [IsGalois ℚ E] in
theorem product1165 {J : Type} [Fintype J] (g : J → Factor) (j : ℤ)
    (a : ℝ) (δ : J → Fin T.m → ℝ) :
    Asymptotic.st (Read.pi (fun i => reading1165 M (scaled1165 T (g i) j)
        (a / (g i).val) (δ i))).cost =
      ∑ i, reported1162 M T [] a (δ i) (g i) / (g i).val := by
  rw [Read.pi_cost,map_sum]
  refine sum_congr rfl fun i _ => ?_
  exact (value1165 M (scaled1165 T (g i) j) (a / (g i).val) (δ i)).trans
    ((mul_div_cancel_left₀ _ (g i).property.ne').symm.trans
      (congrArg (fun x => x / (g i).val) (ordinary1165 M T (g i) j a (δ i)).symm))

open Erdos366.PacketCosts

def factor1165 {D : Type} [Fintype D] (I : D → Band) (t : Factor)
    {k : ℕ} (u : Shell901 D k) : Factor :=
  ⟨t.val / (scale901 I u.val).val,div_pos t.property (scale901 I u.val).property⟩

omit [IsGalois ℚ E] in
theorem shell1165 {D : Type} [Fintype D] (I : D → Band) (t : Factor) (k : ℕ)
    (a : ℝ) (δ : Shell901 D k → Fin T.m → ℝ) :
    t.val * Asymptotic.st (Read.pi (fun i : Shell901 D k =>
        reading1165 M (scaled1165 T (factor1165 I t i) k)
        (a / (factor1165 I t i).val) (δ i))).cost =
      ∑ i : Shell901 D k, (scale901 I i.val).val *
        reported1162 M T [] a (δ i) (factor1165 I t i) := by
  rw [product1165,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : (factor1165 I t i).val = t.val / (scale901 I i.val).val := rfl
  have ht := t.property
  have hs := (scale901 I i.val).property
  rw [h]
  field_simp


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reading1165
#print axioms Erdos366.Skeleton.Neutral.value1165
#print axioms Erdos366.Skeleton.Neutral.product1165
#print axioms Erdos366.Skeleton.Neutral.factor1165
#print axioms Erdos366.Skeleton.Neutral.shell1165
