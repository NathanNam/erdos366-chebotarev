import SK422End
import SK425End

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
  (R : S.Run T L)

set_option maxHeartbeats 8700000
set_option maxRecDepth 14000

variable (c : ∀ i, Fin N → P.Piece i)
  (u : D → Fin N → ∀ m : L.I, P.Assign (R.b m) → L.B)

variable [Fintype J] [Fintype D]
  (f : D → ∀ m : L.I, P.Assign (R.b m) → L.B)

theorem scale426 (i : D) (k : L.ι) (x : R.Data k) :
    R.gauge i k.1 * lift425 R c u i k x =
      R.sensed i k.1 x + ∑ j, R.z k.1 i (j.succ,some (c i j)) *
        L.emb (P.win i).d * u i j k.1 x := by
  rw [lift425, mul_add, R.scaled, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [raised425, ← mul_assoc, ← mul_assoc, phase, mul_div_cancel₀ _ (R.gauge_ne i k.1)]

theorem type426 (i : D) (k : L.ι)
    (hu : ∀ j, (R.env k).Typed (c i j).val (u i j k.1)) :
    (R.env k).Typed (P.win i).cut.I (lift425 R c u i k) := by
  intro x y h
  unfold lift425
  refine congrArg₂ (· + ·) (R.typed_lifted i k h) (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (_ * ·) (((hu j).mono (focus P i (c i j)).le) h)

variable [Finite X] [Nonempty X]

theorem tariff426 [Profiles] [Bose] [Costs]
    (he : ∀ i, ∀ᶠ m in L.u, ∀ x, f i m x = R.sensed i m x +
      ∑ j, R.z m i (j.succ,some (c i j)) * L.emb (P.win i).d * u i j m x)
    (hu : ∀ i, ∀ᶠ m in L.u, ∀ j x, (L.lab m).av (u i j m x) < 1)
    (ht : ∀ i, ∀ᶠ k : L.ι in L.U, ∀ j, (R.env k).Typed (c i j).val (u i j k.1))
    (ha : ∀ (W : World L.series) (z : W.Val R.Data), W.Sees R.base z → ∀ i j,
      W.At (up (P.level S.h T ⟨i,j.succ,c i j⟩)) (fun k w => u i j k.1 (z k w))) :
    paid421 R f ≤ R.raw + (const L.u (S.error T false) + const L.u (S.error T true)) := by
  let Y := fun i (k : L.ι) x => L.red k (lift425 R c u i k x)
  let U := fun i j (k : L.ι) (x : R.Data k) => L.red k (u i j k.1 x)
  refine compare422 R Y f (lift425 R c u) ?_ ?_ c U ?_ ?_
  · intro i
    filter_upwards [ht i] with k hk x y h
    exact congrArg (L.red k) (type426 R c u i k hk h)
  · intro i
    filter_upwards [ht i, reduction425 R c u i (hu i), L.eventually_fst.mpr (he i)] with k hk hr hf
    exact ⟨type426 R c u i k hk, fun x => ⟨(hr x).1,rfl,(scale426 R c u i k x).trans (hf x).symm⟩⟩
  · exact fun i => (reduction425 R c u i (hu i)).mono fun _ hk x => (hk x).2
  · intro W z hz i j
    have hh : W.Typed (c i j).val (fun k w => u i j k.1 (z k w)) :=
      hz.assigns.typed ((ht i).mono fun _ hk => hk j)
    exact ⟨hh.map L.red, (ha W z hz i j).map L.red⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scale426
#print axioms Erdos366.Skeleton.Neutral.type426
#print axioms Erdos366.Skeleton.Neutral.tariff426
