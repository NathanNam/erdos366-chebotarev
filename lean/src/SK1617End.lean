import SK228Invert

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


open WindowPrice
open scoped NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 700000
set_option maxRecDepth 11000
variable {C D I : Type} [Fintype C] [Fintype D] [Fintype I]
  (r : Readings E C G) (M : Matrix D C (𝓞 E)) (h : D → ℝ)
  (N : Matrix I C (𝓞 E)) (k : I → ℝ) {v : FinPlace E} {κ : ℝ}
  (Z : ScaledModel v κ)

theorem clip1617 {W : World Z.series} {u : W.Val (fun _ => r.Ω)}
    (hs : W.Sees ((extension r M h).read Z) u)
    (t : ℝ) (a : Fin r.A) (b : Fin (batch G)) :
    W.At (up (r.floor a + t)) (fun q w (i : {i // t ≤ h i}) => signal r a b (M i.val) (u q w)) := by
  have small : (extension r M (fun j => min t (h j))).read Z ≤ (extension r M h).read Z := by
    simp only [extension,Test.read_sum,Test.read_tap]
    refine Finset.sup_mono_fun fun a _ => Finset.sup_mono_fun fun b _ =>
      Finset.sup_mono_fun fun j _ => ?_
    exact Tap.read_mono Z _ (add_le_add_right (min_le_right _ _) _)
  have hs' := ((seesVectors228 r M _ Z).mp (hs.mono small)).2 a b
  refine World.at_pi.mpr fun i => ?_
  simpa only [min_eq_left i.property] using hs' i.val

theorem dominates1617
    (hf : ∀ i (x y : C → 𝓞 E),
      (∀ j, k i ≤ h j → M.mulVec x j = M.mulVec y j) → N.mulVec x i = N.mulVec y i) :
    (extension r N k).read Z ≤ (extension r M h).read Z := by
  refine Read.le_iff.mpr fun W u hs => (seesVectors228 r N k Z).mpr
    ⟨hs.assigns,fun a b i => ?_⟩
  have obs := clip1617 r M h Z hs (k i) a b
  refine obs.of_factors (.of_forall fun q w w' he => ?_)
  simp only [signalMatrix228] at he ⊢
  exact hf i _ _ (fun j hj => congrFun he ⟨j,hj⟩)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.clip1617
#print axioms Erdos366.Skeleton.Neutral.dominates1617
