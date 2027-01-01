import SK1163Apply
import OAI.NumberTheory.Beal.Sensor.Noises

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


open Finset Real LocalModel LocalModel.BoseImpl Seed ProbeCalculus Profile
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 9000000
set_option maxRecDepth 60000
variable {B A : Type} [Field B] [CharZero B] [Field A] [CharZero A] [IsAlgClosed A]
    {p : Nat.Primes} (L : LocalModel B p) (I : Sector) (σ : A →+* B)
    (P₀ : Finset Nat.Primes)

open Asymptotic ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (M : ScaledModel v κ) (ι₀ : A →+* M.B)


open Sensor World
variable {N : ℕ} (c : Sensor.Curve N)

/-- Spectral 3762–67. All the summands can be separated using a
measurable tie-breaking partition and the complementary probes. -/
theorem recover1163 (hc : c.Valid) {W : World M.series}
    (y : Fin (N+1) → W.Val M.R)
    (hs : W.Has (M.win I .id 0 c.full) (∑ i, y i))
    (he : ∀ j, W.Has (M.win I .id 0 (c.comp j)) (y j)) :
    ∀ j, W.Has (M.win I .id 0 c.full) (y j) := by
  intro j
  have eq : c.full = fun r => max (c.pay j r) (c.comp j r) :=
    funext fun r => (c.max_pay_comp j r).symm
  rw [eq, ← M.win_sup (hc.radial_pay j) (hc.radial_comp j),has_sup]
  refine ⟨?_,he j⟩
  refine WindowPrice.Mux.Schedule.Run.has_of_sum j (hs.mono
    (M.win_mono (hc.radial_pay j) hc.radial_full (fun r _ => c.pay_le_full j r))) ?_
  exact fun k hne => (he k).mono
    (M.win_mono (hc.radial_pay j) (hc.radial_comp k) (fun r _ => c.pay_le_comp hne.symm r))

/-- Bridge between scalar pulls on the sum and the shifted noise floor. -/
theorem pull1163 {W : World M.series} {u : ∀ k, M.R k} {x : W.Val M.R}
    {a d : ℝ} {f : ℝ → ℝ} (hf : Radial 0 f)
    (ha : 0 ≤ a) (hu : M.Val u d) (hx : W.Typed I x) (ht : W.At (up a) x) :
    W.Has (M.win I .id 0 f) (fun k w => u k * x k w) ↔
      (W.shift (-up a)).Has (M.win I .id 0 (listen a d f)) x := by
  let cut : Cut := ⟨I,I,le_rfl⟩
  rw [← has_piece_iff (c:=cut) (hx.map (fun k z => u k * z)),
    has_mul_iff hf ha hu hx ht, has_piece_iff (shift_typed.mpr hx)]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.recover1163
#print axioms Erdos366.Skeleton.Neutral.pull1163
