import SK1207End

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

variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (I : Sector)
    (P₀ : Finset Nat.Primes)

open Asymptotic ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (M : ScaledModel v κ) (ι₀ : A →+* M.B)


open Sensor World
open ProbeCalculus.Internal.Ctx WindowPrice.Mux.Schedule.Run
variable {p : Finset Sector} (a : ↥p → ℝ) (d : ℝ) (t : Curve 0)
    {I : Sector} (hp : I.Partition p) (u : ∀ k, M.R k)
    {X D : M.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
    {A₀ : ∀ k, Env (X k)} {Γ : ProbeCalculus.Internal.Ctx M.series D}
    {p₀ : ∀ k, D k → X k}


theorem two1208 (hv : v.resPrime ∈ P₀) (hne : Nonempty ↥p) (ht : t.Valid)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, a j < t.H) (hu : M.Val u d)
    (hw : ∀ j, t.level j < t.H)
    (w : Fin (0+1) → ∀ k, M.R k) (hw' : ∀ j, M.Val (w j) (t.slope j))
    (x : ∀ k, X k → M.R k) (hx : ∀ᶠ k in M.U, (A₀ k).Typed I (x k))
    (ha₀ : Γ.Assigns A₀ p₀) :
    let B := env1203 (p:=p) P₀ M
    let E₀ := env1163 I P₀ M 0
    let Z := fun k => (A₀ k).prod (B k)
    let m := fun k (z : X k × space1203 (p:=p) P₀ M k) =>
      x k z.1 + mix1205 P₀ M ι₀ u k z.2
    let y := fun k (z : (X k × space1203 (p:=p) P₀ M k) × vec1163 P₀ M 0 k) =>
      m k z.1 + mix1163 P₀ M ι₀ w k z.2
    let b := seeds1203 P₀ M a
    let b₀ := base1163 I P₀ M t
    let R := (b.right A₀).left E₀ ⊔ (b₀.right Z ⊔ (M.win I .id 0 t.full).read y)
    ((Γ.prod (base M.series B)).prod (base M.series E₀)).eval R
        (ProbeCalculus.Internal.grid (ProbeCalculus.Internal.grid p₀ (fun _ => id)) (fun _ => id)) =
      Γ.eval (capped1204 (A₀:=A₀) M a d t hp x) p₀ + b.cost + b₀.cost +
        (toll M I t.resid + ∑ j : ↥p, toll M j.val (listen (a j) d t.cap)) := by
  intro B E₀ Z m y b b₀ R
  have hy := typed1205 P₀ M ι₀ hp u
  have hm : ∀ᶠ k in M.U, (Z k).Typed I (m k) := by
    filter_upwards [hx,hy] with k h₁ h₂
    exact fun _ _ e => congrArg₂ (· + ·) (h₁ e.1) (h₂ e.2)
  refine (remove1202 I P₀ M ι₀ t w hv ht hw hw' m hm
    (ha₀.prod (assigns_base M.series B)) (b.right A₀)).trans ?_
  have e := removeLids1206 P₀ M ι₀ a d t hp u hv hne ht ha hb hu x hx ha₀
  exact (congrArg (fun z => z + b₀.cost + toll M I t.resid) e).trans (by abel)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.two1208
