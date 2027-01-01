import SK1337End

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


open Finset Asymptotic ProbeCalculus.Internal.Ctx
attribute [local instance] Cone.costs
set_option maxHeartbeats 1230000
set_option maxRecDepth 12000
variable {ι : Type} {u : Ultrafilter ι} {C : Series u}
    {X D Y : ι → Type}
    [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
    [∀ k, Finite (Y k)] [∀ k, Nonempty (Y k)]
    {A₀ : ∀ k, Env (X k)}

variable (B : Fresh1247 C X Y) (Γ : ProbeCalculus.Internal.Ctx C D) (p : ∀ k, D k → X k)

def move1338 (s : ι → Plane) : Fresh1247 C X Y where
  env := B.env
  taps k := (B.taps k).shift (s k)
  extra k := (B.extra k).shift (s k)
  sep := B.sep.mono fun _ h => h.shift _

def drift1338 (s : ι → Plane) := Asymptotic.mk u (fun k => (B.env k).drift (s k))

omit [∀ k, Nonempty (X k)] in
theorem moveAttach1338 (s : ι → Plane) :
    (attach1247 B Γ p).shift s = attach1247 (move1338 B s) (Γ.shift s) p := by
  refine ProbeCalculus.Internal.Ctx.ext rfl (funext fun k => ?_)
  simp only [attach1247,arrays1247,move1338,ProbeCalculus.Internal.Ctx.more,
    ProbeCalculus.Internal.Ctx.prod,ProbeCalculus.Internal.Ctx.shift,Body.add_shift,Body.comap_shift]

omit [∀ k, Nonempty (X k)] in
theorem return1338 (s : ι → Plane) :
    (attach1247 (move1338 B (-s)) Γ p).price - Γ.price =
      (attach1247 B (Γ.shift s) p).price - (Γ.shift s).price + drift1338 B (-s) := by
  have h := translated1330 (Γ.shift s) p B (-s)
  rw [moveAttach1338,ProbeCalculus.Internal.Ctx.shift_shift,add_neg_cancel,
    ProbeCalculus.Internal.Ctx.shift_zero] at h
  exact h

theorem retained1338 (s : ι → Plane) (W R : Read C A₀) (hp : Γ.Assigns A₀ p) :
    let Λ := Γ.request (show ProbeCalculus.Internal.Read C A₀ from W).rep p
    amount1247 (attach1247 (move1338 B (-s)) Γ p) (fun k z => p k z.1) W -
      amount1247 Γ p (W ⊔ R) =
    (attach1247 B (Λ.shift s) (fun k z => p k z.1)).price - (Λ.shift s).price -
      Λ.eval R (fun k z => p k z.1) + drift1338 B (-s) := by
  intro Λ
  rw [retain1337 _ Γ p W R hp,return1338]
  exact add_sub_right_comm .. 


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.move1338
#print axioms Erdos366.Skeleton.Neutral.drift1338
#print axioms Erdos366.Skeleton.Neutral.moveAttach1338
#print axioms Erdos366.Skeleton.Neutral.return1338
#print axioms Erdos366.Skeleton.Neutral.retained1338
