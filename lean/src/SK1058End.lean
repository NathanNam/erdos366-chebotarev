import SK1057End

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


open Matrix Real Finset Sensor Profile ScaledModel Erdos366.Chain
variable {K D R I : Type} [Field K] [NumberField K] {v : FinPlace K}
    [Fintype D] [DecidableEq D] [CommRing R]
    {κ : ℝ} {L : ScaledModel v κ}
    {X : L.ι → Type} {N : ℕ} {ps : Program I D R}
    (f : R →+* L.B) (z : L.I → I → L.B) (t : L.I → L.B)
    (hl : ps.length = N)
    (x y : Fin N → D → ∀ j, X j → L.B)
    (u : D → ∀ j, X j → L.B)
set_option maxHeartbeats 1300000
set_option maxRecDepth 44000

def route1058 (k : Fin N) (i : D) (j : L.ι) (a : X j) : L.B :=
  x k i j a + ∑ s, feeds1053 f (z j.1) (t j.1) hl k i s *
    Sum.elim (fun r => x k r j a) (fun r => y k r j a) s

def result1058 (i : D) (j : L.ι) (a : X j) :=
  Erdos366.Chain.output f (z j.1) (t j.1)
    (backward1057 (fun k r => x k r j a))
    (backward1057 (fun k r => y k r j a))
    (fun r => u r j a) ps i

theorem output1058 :
    raw983 (route1058 f z t hl x y) u (fun k m => mix1053 f (z m) (t m) hl k) 0 =
    result1058 (ps:=ps) f z t x y u := by
  funext i j a
  let x' := fun k r => x k r j a
  let y' := fun k r => y k r j a
  let u' := fun r => u r j a
  let W := suffix674 f (z j.1) (t j.1) (backward1057 x') (backward1057 y') u' ps
  have h (k : Fin (N+1)) (r : D) :
      raw983 (route1058 f z t hl x y) u (fun k m => mix1053 f (z m) (t m) hl k) k r j a =
        W k.val r := by
    induction k using Fin.reverseInduction generalizing r with
    | last =>
      rw [raw983,Fin.reverseInduction_last]
      unfold W
      rw [Fin.val_last,last674 _ _ _ _ _ _ _ hl]
    | cast k ih =>
      rw [raw983,Fin.reverseInduction_castSucc,
        show W k.castSucc.val r = _ from recur1057 f (z j.1) (t j.1) hl x' y' u' k r]
      apply congrArg (fun z' => route1058 f z t hl x y k r j a + z')
      exact sum_congr rfl fun m _ => congrArg (fun v' => mix1053 f (z j.1) (t j.1) hl k r m * v') (ih m)
  exact h 0 i

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.route1058
#print axioms Erdos366.Skeleton.Neutral.result1058
#print axioms Erdos366.Skeleton.Neutral.output1058
