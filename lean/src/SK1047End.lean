import SK1046End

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
set_option maxHeartbeats 460000
set_option maxRecDepth 47000

variable {U : Type} [Fintype U] (I : Sector)
    (Y : ι → Type) [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)] (h : U → ℝ)

theorem sensorFree1047 {b : ∀ j, Body (C.lab j) (T j)} (hb : Γ.Free b)
    (q : ∀ j, Body (C.lab j) (T j × (U → Y j))) :
    rawBill1009 C I Y h (Γ.more b).b q (Γ.more b).A - (Γ.more b).price =
      rawBill1009 C I Y h Γ.b q Γ.A - Γ.price := by
  let Ω : ProbeCalculus.Internal.Ctx C (fun j => T j × (U → Y j)) :=
    ⟨fun j => (Γ.A j).prod (Env.pi (fun _ : U => Env.atom I (Y j))),
     fun j => joined1008 h (Γ.b j) (q j), Γ.sep.mono fun j hj => sep1008 h hj (q j)⟩
  have he : Γ.Ext Ω (fun _ => Prod.fst) :=
    ⟨.of_forall fun _ => Env.local_fst, .of_forall fun j => ⟨_,add_assoc ..⟩⟩
  have hz : (Ω.more (fun j => (b j).comap Prod.fst)).price = Ω.price :=
    hb (Δ:=Ω) (f:=fun _ => Prod.fst) he
  have hx : rawBill1009 C I Y h (Γ.more b).b q (Γ.more b).A =
      (Ω.more (fun j => (b j).comap Prod.fst)).price := by
    unfold rawBill1009 price
    apply congrArg (Asymptotic.mk u)
    funext j
    simp only [Ω, more_A, more_b,joined1008,Body.comap_add,add_assoc]
    rw [add_comm ((b j).comap Prod.fst), add_assoc]
  rw [hx,hz,hb.price]
  rfl

theorem windowFree1047 {b : ∀ j, Body (C.lab j) (T j)} (hb : Γ.Free b)
    (W : Read C A) (s : ℝ) :
    ((Γ.more b).shift (fun _ => up s)).eval W p =
      (Γ.shift (fun _ => up s)).eval W p := by
  let R : ProbeCalculus.Internal.Read C A := W
  rw [shift_more]
  exact (free_shift.mpr hb).charge R.rep p

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sensorFree1047
#print axioms Erdos366.Skeleton.Neutral.windowFree1047
