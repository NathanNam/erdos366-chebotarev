import SK1499Group
import SK232Iso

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
variable (p : Plan d G) {I J : Type} [Fintype I] [Fintype J]
    (e : Fin p.A × Alphabet d ≃ I × J)

def groupIso1499 : (XZ d p).Ω ≃ (∀ i, points1499 d p e i) := by
  refine Equiv.ofBijective (fun z i => cut1499 d p e i z) ⟨?_,?_⟩
  · intro z z' hz
    funext k
    obtain ⟨⟨i,j⟩,rfl⟩ := e.symm.surjective k
    exact congrFun (congrFun hz i) j
  · intro y
    let T (k : Fin p.A × Alphabet d) := (p.pkt k.1 k.2).Ω
    let E₀ := Equiv.piCongrLeft T e.symm
    let Y : ∀ k : I × J, T (e.symm k) := fun k => y k.1 k.2
    refine ⟨E₀ Y,?_⟩
    funext i j
    exact congrFun (E₀.symm_apply_apply Y) (i,j)

omit [IsGalois ℚ E] in
theorem groupEnv1499 :
    (XZ d p).env.IsIso (Env.pi (small1499 d p e)) (groupIso1499 d p e) := by
  intro S u v
  constructor
  · exact fun h i => cutLocal1499 d p e i h
  · intro h k
    obtain ⟨⟨i,j⟩,rfl⟩ := e.symm.surjective k
    exact h i j

omit [IsGalois ℚ E] in
theorem groupCost1499 (sys : WindowPrice.System E)
    (T : ∀ i, Test E (small1499 d p e i)) :
    sys.C.cost (∑ i, pull1499 d p e i (T i)) = ∑ i, sys.C.cost (T i) := by
  let V := ∑ i, (T i).pull (show (Env.pi (small1499 d p e)).Local (small1499 d p e i)
    (fun w => w i) from fun _ _ _ h => h i)
  have h : V.pull (groupEnv1499 d p e).local = ∑ i, pull1499 d p e i (T i) := by
    unfold V
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pull_twice]
    rfl
  rw [← h]
  exact (sys.C_transfer.cost_iso (groupEnv1499 d p e) V).trans
    (sys.C_transfer.cost_pi T)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.groupIso1499
#print axioms Erdos366.Skeleton.Neutral.groupEnv1499
#print axioms Erdos366.Skeleton.Neutral.groupCost1499
