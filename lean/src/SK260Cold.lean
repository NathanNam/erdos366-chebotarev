import SK258Ice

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


open WindowPrice Asymptotic
attribute [local instance] Cone.costs
variable {K : Type} [Field K] [NumberField K]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  {e : K →+* F} {S : Gauss.System e} (Z : Gauss.Zoom S)
  {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N)

/-- With zero slot shifts the correction vanishes, leaving the actual
cold cost above the baseline in this laboratory. -/
theorem cold260 (hs : S.Valid) (v₀ : FinPlace K) :
    Tracks (fun T => P.frozen 1 0 0 true Z T -
      (show Asymptotic Z.U from P.baseline 1 T (Z.coldLab v₀) (fun k => Z.b k)))
      (P.cost (Z.coldLab v₀) 0) := by
  simpa [Mux.correction] using ice258 Z P hs v₀ 0

/-- The sensor bound is uniform in the thermal laboratory at the
chosen place, so the difference admits a bounded mean. -/
theorem bounded260 (v₀ v : FinPlace K) {κ : ℝ} (hk : 0 < κ) :
    Mean.Bdd (fun z : Z.Z v κ => P.cost (Z.coldLab v₀) 0 -
      P.cost (Z.thermalLab hk z) 0) := by
  have := bose
  have := profiles
  obtain ⟨M,h⟩ := (WindowPrice.sensorFormula P).2 v κ 0
  exact (Mean.Bdd.const _).sub ⟨M,fun _ => h _⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cold260
#print axioms Erdos366.Skeleton.Neutral.bounded260
