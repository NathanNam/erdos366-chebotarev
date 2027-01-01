import SK1169Read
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


open Finset WindowPrice Profile
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxRecDepth 60000
set_option maxHeartbeats 8000000
variable {v : FinPlace E} {κ : ℝ} (M : ScaledModel v κ) {X : Type} {A : Env X}

variable (T : Test1162 E) (U : Fin T.m → Win E (env1162 T))
def replace1169 : Test1162 E := { T with w := U }

omit [IsGalois ℚ E] in
theorem joined1169 [M.WindowLaws] (hc : ∀ i, (U i).cut = (T.w i).cut)
    (hx : ∀ i z, ((U i).x z:E) / ((U i).d:E) = arg1162 T i z)
    (a : ℝ) (δ : Fin T.m → ℝ) :
    reading1165 M (replace1169 T U) a δ = reading1165 M T a δ := by
  have h :
      (univ.sup fun i => (U i).read M (T.band i) (T.h i - a)
        ((U i).slope v κ + δ i)) =
      (univ.sup fun i => (T.w i).read M (T.band i) (T.h i - a)
        ((T.w i).slope v κ + δ i)) := by
    exact Finset.sup_congr rfl fun i _ =>
      reclear1169 M _ _ (hc i) (hx i) _ _ _
  unfold reading1165
  dsimp only [replace1169]
  exact congrArg₂ (fun x y : Read M.series (fun _ => env1162 T) => x ⊔ y) rfl h

omit [IsGalois ℚ E] in
theorem directions1169 (D : Set ℝ) (ht : allowed1162 D T)
    (hc : ∀ i, (U i).cut = (T.w i).cut) : allowed1162 D (replace1169 T U) := by
  refine ⟨ht.1,ht.2.1,fun i => ?_⟩
  change directions1162 D (U i).cut.I ∧ directions1162 D (U i).cut.J
  rw [hc i]
  exact ht.2.2 i

omit [IsGalois ℚ E] in
theorem original1169 [M.WindowLaws] (hc : ∀ i, (U i).cut = (T.w i).cut)
    (hx : ∀ i z, ((U i).x z:E) / ((U i).d:E) = arg1162 T i z)
    (a : ℝ) (δ : Fin T.m → ℝ) :
    value1162 M (replace1169 T U) a δ = value1162 M T a δ := by
  exact congrArg (fun r : Read M.series (fun _ => env1162 T) => Asymptotic.st r.cost)
    (joined1169 M T U hc hx a δ)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.replace1169
#print axioms Erdos366.Skeleton.Neutral.joined1169
#print axioms Erdos366.Skeleton.Neutral.directions1169
#print axioms Erdos366.Skeleton.Neutral.original1169
