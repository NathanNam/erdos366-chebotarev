import SK998End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {K U X D : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype U]
    {κ : ℝ} {L : ScaledModel v κ} (I : Sector) [Finite X] [Nonempty X]
    (A : Env X) (P : Finset Nat.Primes) {F : Type} [Field F] [CharZero F]
    [IsAlgClosed F] (σ : F →+* L.B)
set_option maxHeartbeats 12700000
set_option maxRecDepth 52000

def signal1003 (U : Type) (f : X → F) (j : L.ι)
    (z : X × (U → alphabet998 L P j)) := σ (f z.1)

omit [Nonempty X] [IsAlgClosed F] [CharZero F] in
theorem signalLift1003 (U : Type) [Fintype U] (f : X → F) (hf : A.Typed I f)
    (ha : ∀ x, IsIntegral ℤ (f x)) :
    lifts982 (L:=L) I (tagged998 I (fun _ => A) P U) (signal1003 P σ U f)
      (fun j z => L.red j (signal1003 P σ U f j z)) := by
  unfold lifts982
  rw [L.eventually_iff]
  refine .of_forall fun m => ?_
  have h := eventually_all.mpr fun z => (L.lab m).eventually_mem_S
    ((L.lab m).mem_O_of_isIntegral ((ha z).map σ.toIntAlgHom))
  filter_upwards [h] with j hj
  exact ⟨fun _ _ e => congrArg σ (hf e.1),fun z => ⟨hj z.1,rfl⟩⟩

omit [IsAlgClosed F] [CharZero F] in
theorem signalTap1003 (h : U → ℝ) {t : ℝ} (r : Read L.series (fun _ => A))
    (f : X → F) (τ : F → F) (hf : Read.tap (up t) (fun _ => f) ≤ r) :
    Read.tap (up t) (fun j z => L.red j (signal1003 P σ U (τ ∘ f) j z)) ≤
      r.prod (noise986 L.series I (alphabet998 L P) h) := by
  apply Read.le_iff.mpr
  intro W z hz
  exact sees_tap.mpr ⟨hz.assigns,(sees_tap.mp ((sees_prod.mp hz).1.mono hf)).2.map
    (fun j a => L.red j (σ (τ a)))⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.signal1003
#print axioms Erdos366.Skeleton.Neutral.signalLift1003
#print axioms Erdos366.Skeleton.Neutral.signalTap1003
