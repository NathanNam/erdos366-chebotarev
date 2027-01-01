import SK1346End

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
    {X D : ι → Type}
    [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]

    {A₀ : ∀ k, Env (X k)}


variable {J : Type} [Fintype J] {Y : J → ι → Type} [∀ j k, Finite (Y j k)]
    [∀ j k, Nonempty (Y j k)] (B : ∀ j, Fresh1247 C X (Y j))
    (Γ : ProbeCalculus.Internal.Ctx C D) (p : ∀ k, D k → X k)

omit [∀ k, Nonempty (X k)] in
theorem commute1347 (s : ι → Plane) :
    attach1247 (joined1248 (fun j => move1338 (B j) s)) Γ p =
      attach1247 (move1338 (joined1248 B) s) Γ p := by
  refine ProbeCalculus.Internal.Ctx.ext rfl (funext fun k => ?_)
  simp only [attach1247,arrays1247,move1338,joined1248,ProbeCalculus.Internal.Ctx.more,
    ProbeCalculus.Internal.Ctx.prod,Body.sum_shift,Body.comap_shift,Body.comap_sum]

theorem clear1347 (s : ι → Plane) (hp : Γ.Assigns A₀ p) :
    amount1247 (attach1247 (joined1248 (fun j => move1338 (B j) (-s))) Γ p)
        (fun k z => p k z.1) (⊥ : Read C A₀) - Γ.price =
      (attach1247 (joined1248 B) (Γ.shift s) p).price - (Γ.shift s).price +
        ∑ j, drift1338 (B j) (-s) := by
  rw [commute1347,← joined1346,← return1338]
  let J' := move1338 (joined1248 B) (-s)
  have he := ProbeCalculus.Internal.Ctx.eval_bot (hp.ext (extension1247 J' Γ p))
  have he' : (attach1247 J' Γ p).eval (⊥ : Read C A₀) (fun k z => p k z.1) = 0 := he
  unfold amount1247
  erw [he',add_zero]

theorem reconcile1347 (s : ι → Plane) (hp : Γ.Assigns A₀ p) (r : Read C A₀)
    (z : J → Asymptotic u) :
    amount1247 (attach1247 (joined1248 (fun j => move1338 (B j) (-s))) Γ p)
        (fun k y => p k y.1) (⊥ : Read C A₀) -
       amount1247 Γ p (⊥ ⊔ r) - ∑ j, (z j + drift1338 (B j) (-s)) =
      (attach1247 (joined1248 B) (Γ.shift s) p).price -
        (Γ.shift s).price - Γ.eval r p - ∑ j, z j := by
  rw [bot_sup_eq,sum_add_distrib]
  change _ - (Γ.price + Γ.eval r p) - _ = _
  rw [← sub_sub _ Γ.price,clear1347 B Γ p s hp]
  abel


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.commute1347
#print axioms Erdos366.Skeleton.Neutral.clear1347
#print axioms Erdos366.Skeleton.Neutral.reconcile1347
