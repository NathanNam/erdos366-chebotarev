import SK198ContactIndex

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


open Erdos366.Layer Erdos366.Transport Erdos366.Cells Erdos366.Fibres
open OAI.NumberTheory.Beal.Jets Global366.RealLocal MeasureTheory
variable (b : Stage d) (a : Padded d) (w : FinPlace E)
local notation "q" => (w.resPrime.val:ℝ)

/-- Unnormalized contact at a frequency of the mesh's base interval. -/
theorem rowPoint198 (u : ℝ) (hu : u ∈ Set.Ico (d.mesh.z 0) (q * d.mesh.z 0)) :
    cost (rowData198 d b a w) (LinearEquiv.refl _ _) 0 u =
      Real.log q * fullFn d.mesh.M (p := w.resPrime) (K := E) ⟨w,rfl⟩
        (rowProfile198 d a) u := by
  let D := rowData198 d b a w
  let := (aligned_finite D u).fintype
  obtain ⟨e,hin,he,hr,hs⟩ := rowIndices198 d b a w u hu
  rw [Erdos366.Embedding.point_contact D (fun _ _ => by
    simp [D,scalar_data,data,Erdos366.Scalar.ones])]
  unfold Erdos366.Embedding.contactSum
  refine Eq.trans (Erdos366.Embedding.unordered_eq (slots D u) (orders D u)
    (fun j => (Fintype.equivFin (aligned D u) j).val)
    (Fin.val_injective.comp (Fintype.equivFin _).injective)) ?_
  exact contactGrid198 (p := w.resPrime) (E := E) ⟨w,rfl⟩
    (fun (k : Fin d.mesh.M) σ => rowProfile198 d a σ (q^k.val*u))
    (slots D u) (orders D u) e hin he hr hs

/-- Each scalar fibre contributes precisely its own packet contact.
The source index is expressed in the stage's actual reading order. -/
theorem rowContact198 (p : Nat.Primes) (v : PPlace E p.val) :
    Erdos366.Scalar.contacts (rowBands198 d b a v.val) (Erdos366.SplitDigits.incl v.val)
      (rowG198 d b a) (rowN198 d b a) (rowPieces198 d b a v.val) =
    fullContactAt (d.mesh.z 0) d.mesh.M v (rowProfile198 d a) := by
  obtain ⟨w,hw⟩ := v
  have hp : p = w.resPrime := Subtype.ext hw.symm
  subst p
  rw [← Erdos366.Scalar.pair_cost]
  let D := rowData198 d b a w
  have hh := Erdos366.Transport.base_band D (LinearEquiv.refl _ _) 0
      (Erdos366.Scalar.trivial_flag w.resPrime E)
      1 (d.mesh.z 0) one_pos d.mesh.positive
  rw [mul_one] at hh
  refine hh.trans ?_
  unfold fullContactAt
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ico
  intro u hu
  change cost D (LinearEquiv.refl _ _) 0 u / u^2 = _
  rw [rowPoint198 d b a w u hu, mul_div_assoc]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rowPoint198
#print axioms Erdos366.Skeleton.Neutral.rowContact198
