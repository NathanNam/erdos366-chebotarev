import SK289Quote
import OAI.NumberTheory.Beal.Sensor.Account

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


open WindowPrice Sensor Profile Asymptotic
open OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open OAI.NumberTheory.Beal.ProbeCalculus.World
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : WindowPrice.Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : WindowPrice.Mux.Schedule P v κ} {T : ℝ}
  (R : S.Run T L) [Fintype J] [Fintype D] [Finite X] [Nonempty X]

set_option maxHeartbeats 8700000
set_option maxRecDepth 14000

variable (i : D) (j : Fin N) (u : P.Noise) {B : L.ι → Type}
    (f : ∀ k : L.ι, 𝓞 K → Seed (R.b k.1) → B k)

def symbol423 (k : L.ι) (x : R.Data k) : B k :=
  f k ((P.win i).x (x.1 (P.page i j))) (x.2 u)

omit [Finite X] [Nonempty X] in
theorem typed423 {I : Sector} (hp : (P.win i).cut.I ≤ I) (hu : u.2.2.val ≤ I)
    (k : L.ι) : (R.env k).Typed I (symbol423 R i j u f k) := by
  intro x y h
  exact congrArg₂ (f k) (((P.win i).typed.mono hp) (h.1 (P.page i j))) (h.2 u hu)

theorem available423 {I : Sector} (hp : (P.win i).cut.I ≤ I) (hu : u.2.2.val ≤ I)
    {a : ℝ} (ha : a ≤ S.raiseBy T (P.page i j)) (hb : a ≤ P.level S.h T u)
    (W : World L.series) (z : W.Val R.Data) (hz : W.Sees R.base z) :
    W.Typed I (fun k w => symbol423 R i j u f k (z k w)) ∧
    W.At (up a) (fun k w => symbol423 R i j u f k (z k w)) := by
  refine ⟨hz.assigns.typed (.of_forall (typed423 R i j u f hp hu)),?_⟩
  obtain ⟨hx,hy⟩ := sees_prod.mp hz
  have h₁ := (R.sees_pageBase.mp hx (P.page i j)).assigns.zero
  have h₂ := (R.sees_noiseBase.mp hy u).zero
  rw [shift_at, sub_neg_eq_add, zero_add] at h₁ h₂
  exact (h₁.cool (b:=up a) (by simp [ha])).map₂
    (h₂.cool (b:=up a) (by simp [hb])) (fun k x y => f k ((P.win i).x x) y)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.symbol423
#print axioms Erdos366.Skeleton.Neutral.typed423
#print axioms Erdos366.Skeleton.Neutral.available423
