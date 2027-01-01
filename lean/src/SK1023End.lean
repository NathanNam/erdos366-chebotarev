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
set_option maxHeartbeats 940000
set_option maxRecDepth 47000

variable {U : Type} [Fintype U] (I : Sector)
    (Y : ι → Type) [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)] (h : U → ℝ)

theorem raw1023 (hx : Γ.Assigns A p) (hh : ∀ k, 0 ≤ h k)
    (W : Read C A)
    {Q : Read C (fun j => (A j).prod (Env.pi (fun _ : U => Env.atom I (Y j))))}
    {q : ∀ j, Body (C.lab j) (X j × (U → Y j))}
    (hq : Q.Realizes q) {e : Asymptotic u}
    (hu : (W.prod (noise986 C I Y h) ⊔ Q).UB (W.prod (noise986 C I Y h)) e) :
    rawBill1009 C I Y h Γ.b
      (fun j => (q j).comap (fun z => (p j z.1,z.2))) Γ.A - Γ.price ≤
      Γ.eval W p + tapBill986 u I Y h + e := by
  have hm : (⊥ : Read C A).prod (noise986 C I Y h) ≤ W.prod (noise986 C I Y h) := by
    refine Read.le_iff.mpr fun _ _ hz => ?_
    obtain ⟨a,b⟩ := World.sees_prod.mp hz
    exact World.sees_prod.mpr ⟨a.mono bot_le,b⟩
  have hp := ambient1022 hx W (noise986 C I Y h)
    ((product987 C I Y h (A:=A) Read.realizes_bot).sup hq)
    (hu.mono (sup_le_sup hm le_rfl) le_rfl)
  rw [noiseCost986 C I Y h hh] at hp
  refine le_trans (sub_le_sub ?_ le_rfl) hp
  apply Asymptotic.mk_mono
  filter_upwards [Γ.sep] with j hj
  refine Costs.cost_mono _ (sep1008 h hj _)
    ((hj.prod (Body.sep_tap (L:=C.lab j) (X:=U → Y j) 0)).add_right _) ?_
  simp only [more_b,prod_b,base_b,
    Body.comap_add,Body.comap_zero,zero_add,Body.comap_sum,Body.comap_tap,Function.comp_def,id_eq]
  simp only [joined1008,add_assoc]
  exact add_le_add le_rfl (le_add_of_nonneg_left (Body.nonneg _))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.raw1023
