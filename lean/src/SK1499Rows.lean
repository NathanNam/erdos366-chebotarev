import SK1499Group
import SK1498End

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


open scoped BigOperators
open Global366.GainLink.Packet
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

open WindowPrice
variable (p : Plan d G) {J : Type} [Fintype J]
  (e : Fin p.A × Alphabet d ≃ Alphabet d × J) (g : J → J → 𝓞 E)
  (M : Rows d) (h : Fin (Count d) → ℝ)

def localTap1499 (i : Alphabet d) (j : J) (b : Fin (batch G)) : Tap E (small1499 d p e i) :=
  ⟨.full p.out,fun z => ∑ y, g j y * (atom1499 d p e i y).value b (z y),by
    intro z z' he
    exact Finset.sum_congr rfl fun y _ =>
      congrArg (g j y * ·) ((atom1499 d p e i y).typed b (he y)),0⟩

def localRows1499 (u : Alphabet d × J → ℝ) (i : Alphabet d) : Test E (small1499 d p e i) :=
  ∑ j, ∑ b, Test.tap (localTap1499 d p e g i j b) (u (i,j))

def atDepth1499 (v : Alphabet d × J) :=
  p.floor (e.symm v).1 + h ((reserveOrder187 d).symm (e.symm v).2)

omit [IsGalois ℚ E] in
theorem splitTaps1499
    (hr : reads1498 (XZ d p) M (reserveOrder187 d).symm e g) :
    extension (XZ d p) M h =
      ∑ i, pull1499 d p e i (localRows1499 d p e g (atDepth1499 d p e h) i) := by
  let r := XZ d p
  let F := fun v : Fin p.A × Fin (Count d) =>
    ∑ b, Test.tap (literal r v.1 b (M v.2)) (p.floor v.1 + h v.2)
  let f := e.symm.trans ((Equiv.refl _).prodCongr (reserveOrder187 d).symm)
  have ht : extension r M h = ∑ v, F v := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [ht,← f.sum_comp F,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [localRows1499,map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  change Test.tap (literal (XZ d p) (e.symm (i,j)).1 b
    (M ((reserveOrder187 d).symm (e.symm (i,j)).2))) (atDepth1499 d p e h (i,j)) =
      Test.pull (cutLocal1499 d p e i) (Test.tap (localTap1499 d p e g i j b) _)
  rw [Test.tap,Test.tap,Test.pull_run]
  apply congrArg (fun t => Test.run (.tap t) (atDepth1499 d p e h (i,j)))
  apply Tap.ext
  · rfl
  · exact funext (hr (i,j) b)
  · rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.localTap1499
#print axioms Erdos366.Skeleton.Neutral.localRows1499
#print axioms Erdos366.Skeleton.Neutral.atDepth1499
#print axioms Erdos366.Skeleton.Neutral.splitTaps1499
