import SK1102End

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


open Gauss OAI.NumberTheory.ExtendedRiemannHypothesis
set_option maxHeartbeats 1050000
set_option maxRecDepth 42000
variable {K B X ν D : Type} [Field K] [Field B] [Fintype D]
    (A : Env X) (V : View Plane X) (hv : V.Separates)
    (N : D → ℕ) (v : ∀ i, Fin (N i+1) → ν)
    (a : ∀ i, Fin (N i+1) → X → K) (ha : ∀ i k x, IsIntegral ℤ (a i k x))
    {n : ℕ} (m : D → Fin (n+1) → ν) (H : ℝ)

variable [Finite ν] (Q : Arena K B) (p : PriceAt B) (w : ν → ℝ)
    (f : D → ℕ → ℝ)

omit [Fintype D] in
theorem mod1103 (hq : Q.Generic p) (h₀ : ∀ i, f i 0 = 0)
    (hw : ∀ i (k : Fin (n+1)), k.val ≠ 0 → w (m i k) = f i k.val)
    (i : D) (k : Fin (n+1)) :
    p.av (marker1102 m (Q.x w) i k) = Real.exp (-f i k.val) := by
  unfold marker1102
  split
  · rename_i h
    rw [h,h₀,map_one,neg_zero,Real.exp_zero]
  · rename_i h
    rw [hq.av_x,hw i k h]

include hv ha in
theorem leg1103 (hq : Q.Generic p) (h₀ : ∀ i, f i 0 = 0)
    (hw : ∀ i (k : Fin (n+1)), k.val ≠ 0 → w (m i k) = f i k.val)
    (i : D) :
    (actual1102 A V N v a m H hv ha).leg Q p w i =
    cut1086 p.lab (input1095 (Q.x w ∘ v i) (fun k x => Q.emb (a i k x))) n (f i) := by
  let z := input1095 (Q.x w ∘ v i) (fun k x => Q.emb (a i k x))
  have hg := (generate1086 p.lab z n (f i) (h₀ i)).rescale (b:=marker1102 m (Q.x w) i)
    (fun k => by rw [PriceModel.av_scl]; exact mod1103 m Q p w f hq h₀ hw i k)
  apply ((actual1102 A V N v a m H hv ha).gen_leg Q p w i).unique
  change (cut1086 p.lab z n (f i)).Gen (fun (k : Fin (n+1)) x =>
    Q.eval w ((actual1102 A V N v a m H hv ha).coeff i k x))
  simp only [Arena.eval,read1102]
  exact hg

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mod1103
#print axioms Erdos366.Skeleton.Neutral.leg1103
