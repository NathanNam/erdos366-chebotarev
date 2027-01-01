import SK1201End
import SK1163Restore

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


open Real Finset LocalModel Profile Sensor Asymptotic ScaledModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 18000000
set_option maxRecDepth 62000

section
open ProbeCalculus.Internal.Ctx
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X Y D H : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
    {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
    {Γ : ProbeCalculus.Internal.Ctx L D} {Δ : ProbeCalculus.Internal.Ctx L H}
    {x : ∀ i, D i → X i} {y : ∀ i, H i → Y i}

theorem left1202 (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (T : ProbeCalculus.Internal.Read L A)
    (R : ProbeCalculus.Internal.Read L (fun i => (A i).prod (B i))) :
    (Γ.prod Δ).eval (T.left B ⊔ R) (ProbeCalculus.Internal.grid x y) =
      Γ.eval T x + ((Γ.request T.rep x).prod Δ).eval R
        (ProbeCalculus.Internal.grid (fun i z => x i z.1) y) := by
  have t : T.left B = ProbeCalculus.Internal.Read.mk _ (T.rep.comap (fun _ => Prod.fst)) := by
    rw [← ProbeCalculus.Internal.Read.comap_mk (Eventually.of_forall fun _ => Env.local_fst),
      ProbeCalculus.Internal.Read.mk_rep]
  rw [t, eval_mk_sup (hx.prod hy)]
  let r i z := T.rep.f i (x i z)
  exact congrArg₂ _ (inc_prod_left _ _ _ r)
    ((Γ.prod_att_left Δ _ r).eval R (ProbeCalculus.Internal.grid (fun i z => x i z.1) y))
end

variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (I : Sector)
    (P₀ : Finset Nat.Primes)

open Asymptotic ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (M : ScaledModel v κ) (ι₀ : A →+* M.B)


open Sensor World
variable {N : ℕ} (c : Sensor.Curve N)

open ProbeCalculus.Internal.Ctx WindowPrice.Mux.Schedule.Run
set_option maxHeartbeats 22000000
variable (u : Fin (N+1) → ∀ k, M.R k)
  {X D : M.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
  [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
  {A₀ : ∀ k, Env (X k)} {Γ : ProbeCalculus.Internal.Ctx M.series D}
  {p₀ : ∀ k, D k → X k}

theorem remove1202 (hp : v.resPrime ∈ P₀) (hc : c.Valid)
    (ht : ∀ j, c.level j < c.H) (hu : ∀ j, M.Val (u j) (c.slope j))
    (x : ∀ k, X k → M.R k) (hx : ∀ᶠ k in M.U, (A₀ k).Typed I (x k))
    (ha : Γ.Assigns A₀ p₀) (T : Read M.series A₀) :
    let B := env1163 I P₀ M N
    let y := mix1163 P₀ M ι₀ u
    let m := fun k (z : X k × vec1163 P₀ M N k) => x k z.1 + y k z.2
    let b := base1163 I P₀ M c
    let f := M.win I .id 0 c.cap
    let g := M.win I .id 0 c.full
    let R := b.right A₀ ⊔ g.read m
    (Γ.prod (base M.series B)).eval (T.left B ⊔ R) (ProbeCalculus.Internal.grid p₀ (fun _ => id)) =
      Γ.eval (T ⊔ (f.read x : Read M.series A₀)) p₀ + b.cost + toll M I c.resid := by
  intro B y m b f g R
  have hb := assigns_base M.series B
  have e := left1202 ha hb T R
  have ht' := restore1163 I P₀ M ι₀ c u hp hc ht hu x hx (ha.ext (Γ.request_ext
    (T : ProbeCalculus.Internal.Read M.series A₀).rep p₀))
  dsimp only at ht'
  refine e.trans ?_
  rw [ht',← add_assoc,← add_assoc]
  exact congrArg (fun w => w + b.cost + toll M I c.resid)
    (eval_sup ha T (f.read x : Read M.series A₀)).symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.left1202
#print axioms Erdos366.Skeleton.Neutral.remove1202
