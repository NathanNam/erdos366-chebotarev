import SK198Extract3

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


open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Erdos366.HeadBlock Erdos366.TwoBlocks Erdos366.ManyBlocks
open Global366.Jet OAI.NumberTheory.Beal.Jets
variable {A ι : Type} [CommRing A] {k m a : ℕ}

open Global366.Jet.L62 Global366.Jet.L63
variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {p : Nat.Primes}
    (φ : A →+* (prism p).R F) (B : Mat m A) (h : IsUnit B)
    (e : Equiv.Perm (Fin m)) (he : IsUnit (B.submatrix e e))
    [Fintype ι] (τ : ι → Erdos366.Layer.Slot p F) (q : ι → ℕ) (b : ι → Fin m → F)
    (hb : Independent τ b)
include hb

/-- A common row clearing transports along the column permutation. Its
denominator corrections are unchanged. -/
theorem volumePerm198 (u : Fin m → Tilt p) (hu : ∀ j, u j ≠ 0) :
    volume τ q (outside φ _ he) (u ∘ e) (fun i => b i ∘ e) =
      volume τ q (outside φ _ h) u b := by
  let C := standard p b
  let D : Clearing p (fun i => b i ∘ e) :=
    ⟨C.scale,C.ne,fun i => C.lift i ∘ e,fun i j => C.rep i (e j)⟩
  have hp := independentPerm198 τ b hb e
  unfold volume
  rw [adjusted_eq τ q (outside φ _ he) (u ∘ e) (fun j => hu (e j)) _ hp D]
  exact congrArg (fun z => z - ∑ i, charge τ q i (C.scale i))
    (colengthPerm198 τ q _ _ e (correctedPerm198 φ B h e he C.lift u))

/-- Permuting both flag axes, every row and all the signed real shifts
preserves the local cost. -/
theorem signedPerm198 (d : Fin m → ℝ) :
    signedCost τ q (outside φ _ he) (fun i => b i ∘ e) (d ∘ e) =
      signedCost τ q (outside φ _ h) b d := by
  have hp := independentPerm198 τ b hb e
  obtain ⟨base,mono,_,_,trans⟩ := signed_laws τ q (outside φ _ he) _ hp
  let H := fun z : Fin m → ℝ => signedCost τ q (outside φ _ he) (fun i => b i ∘ e) (z ∘ e)
  have hH : H = signedCost τ q (outside φ _ h) b := by
    apply signed_unique τ q _ b hb
    · intro u hu
      exact (base (u ∘ e) (fun i => hu (e i))).trans (volumePerm198 φ B h e he τ q b hb u hu)
    · exact fun _ _ hxy => mono (fun i => hxy (e i))
    · exact fun z t => trans (z ∘ e) t
  exact congrFun hH d

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.volumePerm198
#print axioms Erdos366.Skeleton.Neutral.signedPerm198
