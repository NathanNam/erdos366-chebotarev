import SK1036End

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

def price1037 (Γ : ProbeCalculus.Internal.Ctx C T) (j : ι) :=
  (Γ.b j).cost (Γ.A j)

def window1037 (Γ : ProbeCalculus.Internal.Ctx C T) (W : Read C A)
    (p : ∀ j, T j → X j) (j : ι) :=
  let R : ProbeCalculus.Internal.Read C A := W
  price1037 (Γ.request R.rep p) j - price1037 Γ j - price1037 R.rep.P.seed j

theorem windowPrice1037 (W : Read C A) :
    Asymptotic.mk u (window1037 Γ W p) = Γ.eval W p := by
  let R : ProbeCalculus.Internal.Read C A := W
  change Asymptotic.mk u (fun j => (price1037 (Γ.request R.rep p) j - price1037 Γ j)
    - price1037 R.rep.P.seed j) = _
  rw [mk_sub,mk_sub]
  rfl

variable {U : Type} [Fintype U] (I : Sector) (Y : ι → Type)
    [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)] (h : U → ℝ)

def sensor1037 (Γ : ProbeCalculus.Internal.Ctx C T)
    (q : ∀ j, Body (C.lab j) (T j × (U → Y j))) (j : ι) :=
  (joined1008 h (Γ.b j) (q j)).cost
    ((Γ.A j).prod (Env.pi (fun _ : U => Env.atom I (Y j)))) - price1037 Γ j

omit [∀ j, Nonempty (Y j)] in
theorem sensorPrice1037 (Γ : ProbeCalculus.Internal.Ctx C T)
    (q : ∀ j, Body (C.lab j) (T j × (U → Y j))) :
    Asymptotic.mk u (sensor1037 I Y h Γ q) =
      rawBill1009 C I Y h Γ.b q Γ.A - Γ.price := by
  unfold rawBill1009 price
  rw [← mk_sub]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.price1037
#print axioms Erdos366.Skeleton.Neutral.window1037
#print axioms Erdos366.Skeleton.Neutral.windowPrice1037
#print axioms Erdos366.Skeleton.Neutral.sensor1037
#print axioms Erdos366.Skeleton.Neutral.sensorPrice1037
