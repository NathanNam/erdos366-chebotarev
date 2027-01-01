import SK1022End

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


open Finset Real Sensor Profile Asymptotic ScaledModel
attribute [local instance] Cone.costs
open ProbeCalculus.Internal.Ctx
variable {ι : Type} {u : Ultrafilter ι} {C : Series u}
    {X T : ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    {A : ∀ j, Env (X j)} {Γ : ProbeCalculus.Internal.Ctx C T} {p : ∀ j, T j → X j}
set_option maxHeartbeats 10200000
set_option maxRecDepth 47000

variable {U : Type} [Fintype U] (I : Sector)
    (Y : ι → Type) [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)] (h : U → ℝ)

theorem drift1028 (Γ : ProbeCalculus.Internal.Ctx C T)
    (q : ∀ j, Body (C.lab j) (T j × (U → Y j))) {t : ℝ} (ht : 0 ≤ t) :
    let Δ := Γ.shift (fun _ => up t)
    rawBill1009 C I Y (fun k => h k+t) Δ.b (fun j => (q j).shift (up t)) Δ.A -
      Δ.price - tapBill986 u I Y (fun k => h k+t) =
    rawBill1009 C I Y h Γ.b q Γ.A - Γ.price - tapBill986 u I Y h := by
  intro Δ
  have eq : rawBill1009 C I Y (fun k => h k+t) Δ.b (fun j => (q j).shift (up t)) Δ.A =
      rawBill1009 C I Y h Γ.b q Γ.A +
        (Asymptotic.mk u (fun j => (Γ.A j).drift (up t)) + tapBill986 u I Y (fun _ : U => t)) := by
    rw [← drift1007 C I Y Γ.A ht,rawBill1009,rawBill1009,← Asymptotic.mk_add]
    apply Asymptotic.mk_congr
    filter_upwards [Γ.sep] with j hj
    change (joined1008 (fun k => h k+t) ((Γ.b j).shift (up t))
      ((q j).shift (up t))).cost ((Γ.A j).prod (Env.pi (fun _ : U => Env.atom I (Y j)))) = _
    rw [← translate1008,Costs.cost_shift _ (sep1008 h hj (q j))]
  rw [eq,shiftBill988 I Y h t,show Δ.price = _ from price_shift Γ (fun _ => up t)]
  abel

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.drift1028
