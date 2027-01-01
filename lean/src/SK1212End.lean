import SK1211End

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

theorem leftLids1212 (hv : v.resPrime ∈ P₀) (hne : Nonempty ↥p) (ht : t.Valid)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, a j < t.H) (hu : M.Val u d)
    (x : ∀ k, X k → M.R k) (hx : ∀ᶠ k in M.U, (A₀ k).Typed I (x k))
    (ha₀ : Γ.Assigns A₀ p₀) (T : Read M.series A₀) :
    let B := env1203 (p:=p) P₀ M
    let y := mix1205 (p:=p) P₀ M ι₀ u
    let m := fun k (z : X k × space1203 (p:=p) P₀ M k) => x k z.1 + y k z.2
    let b := seeds1203 P₀ M a
    let g := M.win I .id 0 t.cap
    let R := b.right A₀ ⊔ g.read m
    (Γ.prod (base M.series B)).eval (T.left B ⊔ R) (ProbeCalculus.Internal.grid p₀ (fun _ => id)) =
      Γ.eval (T ⊔ capped1204 (A₀:=A₀) M a d t hp x) p₀ + b.cost +
        ∑ j : ↥p, toll M j.val (listen (a j) d t.cap) := by
  intro B y m b g R
  have e := left1202 ha₀ (assigns_base M.series B) T R
  have hg := removeLids1206 P₀ M ι₀ a d t hp u hv hne ht ha hb hu x hx
    (ha₀.ext (Γ.request_ext (T : ProbeCalculus.Internal.Read M.series A₀).rep p₀))
  dsimp only at hg
  refine e.trans ?_
  rw [hg,← add_assoc,← add_assoc]
  exact congrArg (fun z => z + b.cost + (∑ j : ↥p, toll M j.val (listen (a j) d t.cap)))
    (eval_sup ha₀ T (capped1204 (A₀:=A₀) M a d t hp x)).symm

theorem cost1212 (hv : v.resPrime ∈ P₀) (hne : Nonempty ↥p) (ht : t.Valid)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, a j < t.H) (hu : M.Val u d)
    (hw : ∀ j, t.level j < t.H)
    (w : Fin (0+1) → ∀ k, M.R k) (hw' : ∀ j, M.Val (w j) (t.slope j))
    (x : ∀ k, X k → M.R k) (hx : ∀ᶠ k in M.U, (A₀ k).Typed I (x k))
    (T : Read M.series A₀) :
    let B := env1203 (p:=p) P₀ M
    let E₀ := env1163 I P₀ M 0
    let Z := fun k => (A₀ k).prod (B k)
    let m := fun k (z : X k × space1203 (p:=p) P₀ M k) =>
      x k z.1 + mix1205 P₀ M ι₀ u k z.2
    let y := fun k (z : (X k × space1203 (p:=p) P₀ M k) × vec1163 P₀ M 0 k) =>
      m k z.1 + mix1163 P₀ M ι₀ w k z.2
    let b := seeds1203 P₀ M a
    let b₀ := base1163 I P₀ M t
    let R := (T.left B ⊔ b.right A₀).left E₀ ⊔ (b₀.right Z ⊔ (M.win I .id 0 t.full).read y)
    R.cost =
      (T ⊔ capped1204 (A₀:=A₀) M a d t hp x).cost + b.cost + b₀.cost +
        (toll M I t.resid + ∑ j : ↥p, toll M j.val (listen (a j) d t.cap)) := by
  intro B E₀ Z m y b b₀ R
  have hy := typed1205 P₀ M ι₀ hp u
  have hm : ∀ᶠ k in M.U, (Z k).Typed I (m k) := by
    filter_upwards [hx,hy] with k h₁ h₂
    exact fun _ _ e => congrArg₂ (· + ·) (h₁ e.1) (h₂ e.2)
  have ha₀ := assigns_base M.series A₀
  change (base M.series (fun k => (Z k).prod (E₀ k))).eval R (fun _ => id) = _
  rw [base_prod M.series Z E₀,base_prod M.series A₀ B]
  refine (remove1202 I P₀ M ι₀ t w hv ht hw hw' m hm
    (ha₀.prod (assigns_base M.series B)) (T.left B ⊔ b.right A₀)).trans ?_
  have e := leftLids1212 P₀ M ι₀ a d t hp u hv hne ht ha hb hu x hx ha₀ T
  have he := congrArg (fun S : Read M.series Z =>
      ((base M.series A₀).prod (base M.series B)).eval S
        (ProbeCalculus.Internal.grid (fun _ => id) (fun _ => id)))
    (sup_assoc (T.left B) (b.right A₀) ((M.win I .id 0 t.cap).read m))
  have h₁ : ((base M.series A₀).prod (base M.series B)).eval
      (T.left B ⊔ b.right A₀ ⊔ (M.win I .id 0 t.cap).read m)
      (ProbeCalculus.Internal.grid (fun _ => id) (fun _ => id)) =
      (T ⊔ capped1204 (A₀:=A₀) M a d t hp x).cost + b.cost +
      ∑ j : ↥p, toll M j.val (listen (a j) d t.cap) := he.trans e
  exact (congrArg (fun z => z + b₀.cost + toll M I t.resid) h₁).trans (by abel)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.leftLids1212
#print axioms Erdos366.Skeleton.Neutral.cost1212
