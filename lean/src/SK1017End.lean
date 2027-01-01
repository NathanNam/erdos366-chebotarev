import SK1016End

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
variable {K U : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype U]
    {κ : ℝ} {L : ScaledModel v κ} (I : Sector)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 18500000
set_option maxRecDepth 62000


variable (P : Finset Nat.Primes) {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    (σ : F →+* L.B) {Z : Type} [Finite Z] (proj : ∀ j, X j → Z)

def signal1017 (U : Type) (f : Z → F) (j : L.ι)
    (z : X j × (U → alphabet998 L P j)) := σ (f (proj j z.1))

omit [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] [CharZero F] [IsAlgClosed F] in
theorem lift1017 (U : Type) [Fintype U] (f : Z → F)
    (hf : ∀ᶠ j in L.U, (A j).Typed I (f ∘ proj j)) (ha : ∀ x, IsIntegral ℤ (f x)) :
    lifts982 (L:=L) I (tagged998 I A P U) (signal1017 P σ proj U f)
      (fun j z => L.red j (signal1017 P σ proj U f j z)) := by
  unfold lifts982
  rw [L.eventually_iff] at hf ⊢
  filter_upwards [hf] with m hm
  have h := eventually_all.mpr fun z => (L.lab m).eventually_mem_S
    ((L.lab m).mem_O_of_isIntegral ((ha z).map σ.toIntAlgHom))
  filter_upwards [h,hm] with j hj he
  exact ⟨fun _ _ e => congrArg σ (he e.1),fun z => ⟨hj (proj ⟨m,j⟩ z.1),rfl⟩⟩

omit [Finite Z] [IsAlgClosed F] [CharZero F] in
theorem tap1017 (h : U → ℝ) {t : ℝ} (r : Read L.series A)
    (f : Z → F) (hf : Read.tap (up t) (fun j => f ∘ proj j) ≤ r) :
    Read.tap (up t) (fun j z => L.red j (signal1017 P σ proj U f j z)) ≤
      r.prod (noise986 L.series I (alphabet998 L P) h) := by
  apply Read.le_iff.mpr
  intro W z hz
  exact sees_tap.mpr ⟨hz.assigns,(sees_tap.mp ((sees_prod.mp hz).1.mono hf)).2.map
    (fun j a => L.red j (σ a))⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.signal1017
#print axioms Erdos366.Skeleton.Neutral.lift1017
#print axioms Erdos366.Skeleton.Neutral.tap1017
