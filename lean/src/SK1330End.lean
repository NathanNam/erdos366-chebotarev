import SK1329End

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


open Finset Sensor Profile Asymptotic ScaledModel ProbeCalculus.Internal.Ctx
attribute [local instance] Cone.costs
set_option maxHeartbeats 1850000
set_option maxRecDepth 47000
variable {ι : Type} {u : Ultrafilter ι} {C : Series u}
    {X T : ι → Type} [∀ k, Finite (X k)] 
    [∀ k, Finite (T k)] [∀ k, Nonempty (T k)]
    {U : Type} [Fintype U] (I : Sector) (Y : ι → Type)
    [∀ k, Finite (Y k)] [∀ k, Nonempty (Y k)] (h : U → ℝ)
    (w : ∀ k, Body (C.lab k) (X k × (U → Y k)))
    (Γ : ProbeCalculus.Internal.Ctx C T) (p : ∀ k, T k → X k)

def fresh1330 : Fresh1247 C X (fun k => U → Y k) where
  env k := Env.pi (fun _ : U => Env.atom I (Y k))
  taps k := ∑ i, Body.tap (C.lab k) (up (h i)) (fun z => z i)
  extra := w
  sep := by
    refine .of_forall fun k => ?_
    have ht := Body.sep_pi (Y:=fun _ : U => Y k)
      (b:=fun i => Body.tap (C.lab k) (up (h i)) id)
      (fun i => Body.sep_tap _)
    simpa only [Body.comap_tap,Function.comp_def,id_eq] using ht

theorem increment1330 :
    let q := fun k => (w k).comap (fun y : T k × (U → Y k) => (p k y.1,y.2))
    Asymptotic.mk u (sensor1037 I Y h Γ q) =
      (attach1247 (fresh1330 I Y h w) Γ p).price - Γ.price := by
  intro q
  rw [sensorPrice1037]
  refine congrArg (· - Γ.price) ?_
  unfold rawBill1009
  apply congrArg (Asymptotic.mk u)
  funext k
  simp only [attach1247,ProbeCalculus.Internal.Ctx.more,ProbeCalculus.Internal.Ctx.prod,
    arrays1247,fresh1330,joined1008,Body.comap_sum,Body.comap_tap,Function.comp_def]
  rfl

section
variable {Z : ι → Type} [∀ k, Finite (Z k)] [∀ k, Nonempty (Z k)]
    (B : Fresh1247 C X Z)

theorem translated1330 (s : ι → Plane) :
    ((attach1247 B Γ p).shift s).price - (Γ.shift s).price =
      (attach1247 B Γ p).price - Γ.price +
        Asymptotic.mk u (fun k => (B.env k).drift (s k)) := by
  have he : (fun k => ((attach1247 B Γ p).A k).drift (s k)) =
      fun k => (Γ.A k).drift (s k) + (B.env k).drift (s k) := by
    funext k
    exact ProbeCalculus.Internal.drift_prod (C.lab k) _ _ _
  rw [price_shift,price_shift,he,Asymptotic.mk_add]
  abel
end


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fresh1330
#print axioms Erdos366.Skeleton.Neutral.increment1330
#print axioms Erdos366.Skeleton.Neutral.translated1330
