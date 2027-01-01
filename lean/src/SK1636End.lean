import SK213Noise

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


variable {ι : Type} {u : Ultrafilter ι} {Λ : Series u}
  {X U : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
  [∀ i, Finite (U i)] [∀ i, Nonempty (U i)]
  {A : ∀ i, Env (X i)} {B : ∀ i, Env (U i)}
  (R : Read Λ A) (S₀ : Read Λ B)
  {J : Type} (s : Finset J) {F : J → ι → Type}
  [∀ j i, Finite (F j i)] [∀ j i, AddCommGroup (F j i)] {I : J → Sector}
  (Q : ∀ j, Probe Λ (I j) (F j))
  (f : ∀ j i, X i → F j i) (g : ∀ j i, U i → F j i)
  (hf : ∀ j ∈ s, ∀ᶠ i in u, (A i).Typed (I j) (f j i))
  (hg : ∀ j ∈ s, ∀ᶠ i in u, (B i).Typed (I j) (g j i))

include hf hg
theorem recover1636 :
    (S₀ ⊔ s.sup (fun j => (Q j).read (g j))).right A ≤
      ((R.prod S₀) ⊔ s.sup (fun j => (Q j).read
        (fun i z => f j i z.1 + g j i z.2))) ⊔
      (s.sup (fun j => (Q j).read (f j)) : Read Λ A).left B := by
  refine Read.le_iff.mpr fun W z hz => World.sees_right.mpr ⟨hz.assigns,?_⟩
  obtain ⟨h,hD⟩ := World.sees_sup.mp hz
  obtain ⟨h₀,hq⟩ := World.sees_sup.mp h
  have hs := (World.sees_prod.mp h₀).2
  refine World.sees_sup.mpr ⟨hs,World.sees_finset_sup.mpr ⟨hs.assigns,?_⟩⟩
  intro j hj
  have htyped : ∀ᶠ i in u, ((A i).prod (B i)).Typed (I j)
      (fun z => f j i z.1 + g j i z.2) := by
    filter_upwards [hf j hj,hg j hj] with i hi ki
    exact fun _ _ e => congrArg₂ (· + ·) (hi e.1) (ki e.2)
  have hmix := ((World.sees_read htyped).mp ((World.sees_finset_sup.mp hq).2 j hj)).2
  have hx := ((World.sees_read (hf j hj)).mp
    ((World.sees_finset_sup.mp (World.sees_left.mp hD).2).2 j hj)).2
  refine (World.sees_read (hg j hj)).mpr ⟨hs.assigns, (hmix.sub hx).congr ?_⟩
  exact .of_forall fun i => funext fun w => add_sub_cancel_left _ _

theorem sum1636 :
    R.cost + (S₀ ⊔ s.sup (fun j => (Q j).read (g j))).cost ≤
      ((R.prod S₀) ⊔ s.sup (fun j => (Q j).read
        (fun i z => f j i z.1 + g j i z.2))).cost := by
  exact Read.cost_decouple' (le_sup_left.trans le_sup_left)
    (s.sup (fun j => (Q j).read (f j)) : Read Λ A)
    (recover1636 R S₀ s Q f g hf hg)

theorem joint1636 :
    (S₀ ⊔ s.sup (fun j => (Q j).read (g j))).cost - S₀.cost ≤
      ((R.prod S₀) ⊔ s.sup (fun j => (Q j).read
        (fun i z => f j i z.1 + g j i z.2))).cost - (R.prod S₀).cost := by
  rw [Read.prod_cost,sub_add_eq_sub_sub,sub_le_sub_iff_right,le_sub_iff_add_le,add_comm]
  exact sum1636 R S₀ s Q f g hf hg

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.recover1636
#print axioms Erdos366.Skeleton.Neutral.sum1636
#print axioms Erdos366.Skeleton.Neutral.joint1636
