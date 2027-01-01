import SK1283End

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


open Finset WindowPrice Asymptotic ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 8500000
set_option maxRecDepth 85000
variable {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A] [CharZero A]
    {i : K →+* A} {U : Gauss.System i} (Z : Gauss.Zoom U)
    (v₀ : FinPlace K) {v : FinPlace K} {κ : ℝ} (hk : 0 < κ)

variable {n : ℕ} {T : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 T φ)

theorem split1284 :
    (Nonempty (Ordinary1178 Q) ∨ Nonempty (Fin Q.k)) ∨
      (IsEmpty (Fin Q.k) ∧ ∀ u, IsEmpty (Fin (T u).m)) := by
  by_cases h : Nonempty (Fin Q.k)
  · exact .inl (.inr h)
  by_cases g : Nonempty (Ordinary1178 Q)
  · exact .inl (.inl g)
  refine .inr ⟨not_nonempty_iff.mp h,fun u => ⟨fun j => g ⟨⟨⟨u,j⟩,?_⟩⟩⟩⟩
  rintro ⟨z,_⟩
  exact h ⟨z.1⟩

theorem empty1284 (hu : U.Valid) [IsEmpty (Fin Q.k)] [∀ u, IsEmpty (Fin (T u).m)]
    (V : Finset (FinPlace K)) (a : ℝ) :
    let C := fun u => value1162 (Z.coldLab v₀) (T u) a 0
    let W := fun (v : FinPlace K) u => Z.mean v κ (fun z =>
      value1162 (Z.thermalLab hk z) (T u) a 0)
    let C' := fun (v : InfinitePlace K) u => value1162 (Z.coldLab v₀) (T u) a
      (fun j => match Q.r u j with
        | some B => κ * B v
        | none => 0)
    (∑ u, ∑ v ∈ V, v.place.weight * (C u - W v u)) =
      ∑ v, (Place.inf v).weight * ((∑ u, (C' v u - C u)) + κ * arch1162 T Q v) := by
  intro C W C'
  have hW (v : FinPlace K) (u : Fin n) : W v u = C u := by
    have h : (fun z : Z.Z v κ => value1162 (Z.thermalLab hk z) (T u) a 0) =
        fun _ => C u := funext fun z => (fixedPrice1283 Z v₀ hk hu (T:=T u) a z 0).symm
    unfold W
    rw [h]
    simp
  have hC (v : InfinitePlace K) (u : Fin n) : C' v u = C u :=
    congrArg (value1162 (Z.coldLab v₀) (T u) a) (Subsingleton.elim ..)
  have ha (v : InfinitePlace K) : arch1162 T Q v = 0 := by
    simp [arch1162]
  simp [hW,hC,ha]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.split1284
#print axioms Erdos366.Skeleton.Neutral.empty1284
