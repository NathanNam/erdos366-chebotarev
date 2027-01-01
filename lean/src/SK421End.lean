import SK421Lift
import SK419Cap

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
  (Y : D → ∀ k, R.Data k → L.R k)
set_option maxHeartbeats 8700000
set_option maxRecDepth 14000

open WindowPrice.Mux
variable (f : D → ∀ m : L.I, P.Assign (R.b m) → L.B)
  (Z : D → ∀ k, R.Data k → L.B)

def paid421 : Asymptotic L.u :=
  mk L.u fun m =>
    (Body.view (L.lab m).toPriceAt.lab (R.hardware m).tap +
      ∑ i, (Leg.power (L.lab m).toPriceAt.lab (f i m)).atSite (up (height S.h T))).cost
        (R.hardware m).env

theorem total421 [Profiles] [Bose]
    (hy : ∀ i, ∀ᶠ k in L.U, (R.env k).Typed (P.win i).cut.I (Y i k))
    (hz : ∀ i, ∀ᶠ k in L.U, (R.env k).Typed (P.win i).cut.I (Z i k) ∧
      ∀ x, Z i k x ∈ (L.lab k.1).S k.2 ∧ L.red k (Z i k x) = Y i k x ∧
        R.gauge i k.1 * Z i k x = f i k.1 x) :
    (altered419 R Y R.full).cost = outer L.u (LocalModel.U L.B) (paid421 R f) := by
  have h := R.realizes_base.sup (Read.realizes_finset_sup
    (d := Finset.univ) (fun i _ => hinge421 R Y f Z hy hz i))
  change (R.base ⊔ Finset.univ.sup (read421 R Y)).cost = _
  rw [h.cost, paid421, outer_mk]
  congr 1
  funext k
  rw [← add_assoc, add_comm (Body.tap ..), PowerPrice.Rig.absorb_tap]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.paid421
#print axioms Erdos366.Skeleton.Neutral.total421
