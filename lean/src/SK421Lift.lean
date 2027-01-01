import SK289Quote
import OAI.NumberTheory.Beal.Sensor.Account
import OAI.NumberTheory.Beal.Sensor.Send
import OAI.NumberTheory.Beal.Profile.Hinge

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

def read421 (i : D) : Read L.series R.env :=
  Finset.univ.sup fun a => (L.view (focus P i a) .id 0 (R.full i a)).read (Y i)

def body421 (i : D) (k : L.ι) : Body (L.series.lab k) (R.Data k) :=
  (Leg.power (L.series.lab k) (f i k.1)).atSite (up (height S.h T))

variable [Profiles]

theorem whole421 (i : D) (hy : ∀ᶠ k in L.U, (R.env k).Typed (P.win i).cut.I (Y i k)) :
    read421 R Y i =
      (L.win (P.win i).cut.I .id 0 (R.full i (P.core i))).read (Y i) := by
  refine Read.ext fun W x hx => ?_
  simp only [read421, sees_finset_sup, sees_read hy, hx,
    Finset.mem_univ, true_and, forall_true_left]
  exact (has_full_iff (P.win i).cut.partition_parts ⟨P.core i⟩ (R.radial_full i (P.core i))).symm

theorem hinge421 [Bose]
    (hy : ∀ i, ∀ᶠ k in L.U, (R.env k).Typed (P.win i).cut.I (Y i k))
    (hz : ∀ i, ∀ᶠ k in L.U, (R.env k).Typed (P.win i).cut.I (Z i k) ∧
      ∀ x, Z i k x ∈ (L.lab k.1).S k.2 ∧ L.red k (Z i k x) = Y i k x ∧
        R.gauge i k.1 * Z i k x = f i k.1 x) (i : D) :
    (read421 R Y i).Realizes (body421 R f i) := by
  have hl : ∀ᶠ k in L.U, Y i k = fun x => L.red k (Z i k x) :=
    (hz i).mono fun _ hk => funext fun x => (hk.2 x).2.1.symm
  rw [whole421 R Y i (hy i), Probe.read_congr (hy i) hl]
  have hu := Eventually.of_forall (f := L.u.toFilter) (R.av_gauge i)
  have hx := (hz i).mono fun k hk => And.intro hk.1 (fun x => (hk.2 x).1)
  refine (L.realizes_hinge (t := height S.h T)
    (P.floorScore_pos S.pos R.ok.t_pos i) hu hx).congr ?_
  filter_upwards [hz i] with k hk
  have he : (fun x => R.gauge i k.1 * Z i k x) = f i k.1 :=
    funext fun x => (hk.2 x).2.2
  rw [he]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.read421
#print axioms Erdos366.Skeleton.Neutral.body421
#print axioms Erdos366.Skeleton.Neutral.whole421
#print axioms Erdos366.Skeleton.Neutral.hinge421
