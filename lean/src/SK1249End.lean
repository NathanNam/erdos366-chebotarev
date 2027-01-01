import SK1248End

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


open Finset Asymptotic ProbeCalculus.Internal.Ctx
attribute [local instance] Cone.costs
set_option maxHeartbeats 12000000
set_option maxRecDepth 56000
variable {ι : Type} {u : Ultrafilter ι} {C : Series u}
    {X D Y : ι → Type}
    [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
    [∀ k, Finite (Y k)] [∀ k, Nonempty (Y k)]
    {A₀ : ∀ k, Env (X k)}

variable {J : Type} [Fintype J] {N : J → ι → Type} [∀ j k, Finite (N j k)]
    [∀ j k, Nonempty (N j k)] (B : ∀ j, Fresh1247 C X (N j))
    (Γ : ProbeCalculus.Internal.Ctx C D) (p : ∀ k, D k → X k)

def split1249 (i : J) (k : ι) :
    (D k × (∀ j, N j k)) ≃ (D k × (∀ j : {j // j ≠ i}, N j.val k)) × N i k :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.piSplitAt i (fun j => N j k)).trans
    (Equiv.prodComm ..))).trans (Equiv.prodAssoc ..).symm

theorem remove1249 (i : J) (W : Read C A₀) :
    let B' := fun j : {j // j ≠ i} => B j.val
    let Δ := attach1247 (joined1248 B') Γ p
    let y := fun k z => p k (Prod.fst (z : D k × (∀ j : {j // j ≠ i}, N j.val k)))
    amount1247 (attach1247 (joined1248 B) Γ p) (fun k z => p k z.1) W =
      amount1247 (attach1247 (B i) Δ y) (fun k z => y k z.1) W := by
  intro B' Δ y
  have h : (attach1247 (B i) Δ y).Iso (attach1247 (joined1248 B) Γ p)
      (split1249 (D:=D) (N:=N) i) := by
    constructor
    · refine .of_forall fun k I a b => ⟨fun h => ⟨⟨h.1,fun j => h.2 j.val⟩,h.2 i⟩,?_⟩
      intro h
      refine ⟨h.1.1,fun j => ?_⟩
      by_cases e : j = i
      · subst j; exact h.2
      exact h.1.2 ⟨j,e⟩
    refine .of_forall fun k => ?_
    simp only [attach1247,arrays1247,joined1248,Δ,y,B',more_b,prod_b,Body.comap_add,Body.comap_sum,Body.comap_comap,
      Function.comp_def]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i,Fintype.sum_eq_add_sum_subtype_ne _ i]
    have perm {G : Type 1} [AddCommMonoid G] (r a b c d : G) :
        r + (a+b) + (c+d) = r + b + d + a + c := by ac_rfl
    exact perm (G:=Body (C.lab k) (D k × (∀ j, N j k))) _ _ _ _ _
  exact invariant1247 (attach1247 (B i) Δ y) (fun k z => y k z.1) h W


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.split1249
#print axioms Erdos366.Skeleton.Neutral.remove1249
