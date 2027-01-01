import SK1495Paired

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


open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open Erdos366.TwoCuts
open scoped BigOperators
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {J K N : Type} (e : J ≃ K ⊕ N) (X : J → Type)

def split1504 : (∀ j, X j) ≃ ((∀ k, X (e.symm (.inl k))) × (∀ n, X (e.symm (.inr n)))) :=
  (Equiv.piCongrLeft X e.symm).symm.trans
    (Equiv.sumPiEquivProdPi (fun w => X (e.symm w)))

variable [Fintype J] [Fintype K] [Fintype N]

theorem splitEnv1504 (A : ∀ j, Env (X j)) :
    (Env.pi A).IsIso
      ((Env.pi (X := fun k : K => X (e.symm (.inl k))) (fun k => A (e.symm (.inl k)))).prod
       (Env.pi (X := fun n : N => X (e.symm (.inr n))) (fun n => A (e.symm (.inr n)))))
      (split1504 e X) := by
  intro I x y
  constructor
  · exact fun h => ⟨fun k => h (e.symm (.inl k)),fun n => h (e.symm (.inr n))⟩
  · rintro ⟨l,r⟩ j
    obtain ⟨w,rfl⟩ := e.symm.surjective j
    cases w with
    | inl k => exact l k
    | inr n => exact r n

def productBody1504 {X : J → Type} (b : ∀ j, Family (X j)) : Family (∀ j, X j) :=
  fun P => ∑ j, (b j P).comap (fun x => x j)

-- The first elaboration lacked the two Finite instances required by
-- jointBody1494 itself. Make precisely those typeclass arguments explicit.
variable [Finite (∀ k : K, X (e.symm (.inl k)))] [Finite (∀ n : N, X (e.symm (.inr n)))]

theorem splitBody1504 (b : ∀ j, Family (X j)) (P : PriceModel) :
    (jointBody1494
      (productBody1504 (X := fun k : K => X (e.symm (.inl k))) (fun k => b (e.symm (.inl k))))
      (productBody1504 (X := fun n : N => X (e.symm (.inr n))) (fun n => b (e.symm (.inr n))))
      P).comap (split1504 e X) = productBody1504 b P := by
  have h := e.symm.sum_comp (fun j => (b j P).comap (fun x : (∀ j, X j) => x j))
  rw [Fintype.sum_sum_type] at h
  simp only [jointBody1494,productBody1504,Body.comap_add,Body.comap_sum,Body.comap_comap]
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.split1504
#print axioms Erdos366.Skeleton.Neutral.splitEnv1504
#print axioms Erdos366.Skeleton.Neutral.productBody1504
#print axioms Erdos366.Skeleton.Neutral.splitBody1504
