import SK1009End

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
variable {ι U : Type} {u : Ultrafilter ι} (C : Series u) [Fintype U]
    (I : Sector) (Y : ι → Type) [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)]
    (h : U → ℝ)
set_option maxHeartbeats 6700000
set_option maxRecDepth 35000


variable {X : ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)}


theorem invariant1010 {b : ∀ j, Body (C.lab j) (X j)} (hb : ∀ j, (b j).Sep)
    (q : ∀ j, Body (C.lab j) (X j × (U → Y j))) (A : ∀ j, Env (X j))
    (bare windows : Read C A) (integral : Asymptotic u)
    {t : ℝ} (ht : 0 ≤ t) :
    (rawBill1009 C I Y (fun k => h k+t) (fun j => (b j).shift (up t))
        (fun j => (q j).shift (up t)) A - (bare.raise t).cost) -
        (tapBill986 u I Y (fun k => h k+t) + integral) -
        ((windows.raise t).cost - (bare.raise t).cost) =
    (rawBill1009 C I Y h b q A - bare.cost) -
        (tapBill986 u I Y h + integral) - (windows.cost - bare.cost) := by
  rw [translate1009 C I Y h hb q A ht,shiftBill988 I Y h t,
    Read.cost_raise_sub windows bare ht, Read.cost_raise bare ht,
    Read.cost_tap_drift ht]
  abel

theorem return1010 {b : ∀ j, Body (C.lab j) (X j)} (hb : ∀ j, (b j).Sep)
    (q : ∀ j, Body (C.lab j) (X j × (U → Y j))) (A : ∀ j, Env (X j))
    (bare windows : Read C A) (integral fee : Asymptotic u)
    {t : ℝ} (ht : 0 ≤ t)
    (hp : (bill989 C I Y (fun k => h k+t) (fun j => (b j).shift (up t))
        (fun j => (q j).shift (up t)) A - (bare.raise t).cost) -
        (tapBill986 u I Y (fun k => h k+t) + integral) -
        ((windows.raise t).cost - (bare.raise t).cost) ≤ fee) :
    (rawBill1009 C I Y h b q A - bare.cost) -
        (tapBill986 u I Y h + integral) - (windows.cost - bare.cost) ≤ fee := by
  rw [← invariant1010 C I Y h hb q A bare windows integral ht]
  refine le_trans ?_ hp
  gcongr
  exact compare1009 C I Y _ (fun j => (hb j).shift (up t)) _ _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.invariant1010
#print axioms Erdos366.Skeleton.Neutral.return1010
