import SK198Extract1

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Erdos366.HeadBlock Erdos366.TwoBlocks Erdos366.ManyBlocks
open Global366.Jet OAI.NumberTheory.Beal.Jets
variable {A ι : Type} [CommRing A] {k m a : ℕ}

variable {C : Type} [CommRing C]

/-- The map from new flag coordinates to unflagged coordinates
commutes with simultaneous row and column permutation of the basis. -/
theorem outsidePerm198 (φ : A →+* C) (B : Mat m A) (h : IsUnit B)
    (e : Equiv.Perm (Fin m)) (he : IsUnit (B.submatrix e e)) (z : Fin m → C) :
    outside φ _ he (z ∘ e) = (outside φ _ h z) ∘ e := by
  let F := outside φ _ h
  let F' := outside φ _ he
  apply F'.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change z ∘ e = Matrix.toLin' ((B.submatrix e e).map φ) ((F z) ∘ e)
  have hz : Matrix.toLin' (B.map φ) (F z) = z := F.symm_apply_apply z
  funext i
  change z (e i) = _
  rw [← congrFun hz (e i)]
  exact (Equiv.sum_comp e (fun j => (B.map φ) (e i) j * (F z) j)).symm

variable {p : Nat.Primes} {F : Type} [Field F]

theorem independentPerm198 [Finite ι] (τ : ι → Erdos366.Layer.Slot p F)
    (b : ι → Fin m → F) (hb : Independent τ b) (e : Equiv.Perm (Fin m)) :
    Independent τ (fun i => b i ∘ e) := by
  intro i
  refine projectFree182 _ (hb i) id Function.injective_id ?_
  exact fun x => ⟨e.symm x,fun j => by simp⟩

/-- The vector of shifted readings is unchanged when the same permutation
is applied to the coefficients, both flag axes, the taps and the input. -/
theorem correctedPerm198 [NumberField F] (φ : A →+* (prism p).R F) (B : Mat m A) (h : IsUnit B)
    (e : Equiv.Perm (Fin m)) (he : IsUnit (B.submatrix e e))
    (b : ι → Fin m → (prism p).R F) (u : Fin m → Tilt p) (z : Fin m → (prism p).R F) :
    Erdos366.Layer.corrected (fun i => b i ∘ e) (outside φ _ he) (u ∘ e) (z ∘ e) =
      Erdos366.Layer.corrected b (outside φ _ h) u z := by
  let x := Erdos366.Layer.taps (fun j => Global366.Jet.L63.cutoff p ((prism p).R F) (u j)) z
  change Erdos366.Layer.rowMap (fun i => b i ∘ e) (outside φ _ he (x ∘ e)) =
    Erdos366.Layer.rowMap b (outside φ _ h x)
  rw [outsidePerm198]
  funext i
  exact Equiv.sum_comp e (fun j => b i j * outside φ _ h x j)

/-- Equal sets of request vectors give literally equal quotients. -/
theorem colengthPerm198 [NumberField F] [IsGalois ℚ F] (τ : ι → Erdos366.Layer.Slot p F)
    (q : ι → ℕ)
    (M N : Col ((prism p).R F) m →ₗ[(prism p).R F] (ι → (prism p).R F))
    (e : Equiv.Perm (Fin m)) (h : ∀ z, M (z ∘ e) = N z) :
    colength τ M q = colength τ N q := by
  have eq : LinearMap.range (requests (parameter τ) M q) =
      LinearMap.range (requests (parameter τ) N q) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨x ∘ e.symm,?_⟩
      simp only [requests,LinearMap.comp_apply,← h,Function.comp_assoc,
        Equiv.symm_comp_self,Function.comp_id]
    · rintro ⟨x,rfl⟩
      exact ⟨x ∘ e,congrArg (reduceAt (parameter τ) q) (h x)⟩
  unfold colength mass Coker
  rw [eq]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.outsidePerm198
#print axioms Erdos366.Skeleton.Neutral.independentPerm198
#print axioms Erdos366.Skeleton.Neutral.correctedPerm198
#print axioms Erdos366.Skeleton.Neutral.colengthPerm198
