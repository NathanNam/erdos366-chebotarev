import SK1212End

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


def transcript1213 (I : Sector) (w : Fin (0+1) → ∀ k, M.R k)
    (x : ∀ k, X k → M.R k) (T : Read M.series A₀) : 
    Read M.series (fun k => ((A₀ k).prod (env1203 (p:=p) P₀ M k)).prod (env1163 I P₀ M 0 k)) :=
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
    R

theorem exact1213 (hv : v.resPrime ∈ P₀) (hne : Nonempty ↥p)
    (B : Band) (S b α β c q : ℝ) (h : ↥p → ℝ)
    (ht : (terminal1201 (S^2) S (S^2*B.lo+α) (S*B.hi+β) q).Valid)
    (ha : ∀ j, 0 ≤ h j+S) (hh : ∀ j, h j+S < S^2+S)
    (hs : 0 < S^2+S) (hb : 0 ≤ b+S)
    (v₁ v₂ : ∀ k, M.R k) (hn : M.Val v₁ (c+q)) (hv₂ : M.Val v₂ (S*B.hi+β+q))
    (hu : M.Val u q)
    (x : ∀ k, X k → M.R k) (hx : ∀ᶠ k in M.U, (A₀ k).Typed I (x k))
    (T : Read M.series A₀) :
    let t₀ := terminal1201 (S^2) S (S^2*B.lo+α) (S*B.hi+β) q
    let a₀ := fun j => h j+S
    let Q := transcript1213 P₀ M ι₀ a₀ t₀ v₁ I (fun _ => v₂)
      (fun k z => u k * x k z) (T.raise (b+S))
    Q.cost = ((T ⊔ short1209 M hp (S^2) S b B.lo B.hi α β c h x).raise (b+S)).cost +
      (seeds1203 P₀ M a₀).cost + (base1163 I P₀ M t₀).cost +
        ∑ j : ↥p, toll M j.val (lidCost1196 (S^2) S (h j) B.lo B.hi α β c) := by
  intro t₀ a₀ Q
  have hy : ∀ᶠ k in M.U, (A₀ k).Typed I (fun z => u k * x k z) :=
    hx.mono fun k hh' => hh'.post (fun z => u k * z)
  refine (cost1212 P₀ M ι₀ a₀ (c+q) t₀ hp v₁ hv hne ht ha hh hn
    (fun _ => hs) (fun _ => v₂) (fun _ => hv₂) _ hy (T.raise (b+S))).trans ?_
  have h₁ := original1209 M hp u (S^2) S b B.lo B.hi α β c q h ht ha hn.nonneg hb hu x hx T
  have h₂ := jointBill1207 M hp (S^2) S B.lo B.hi α β c q h ht ha hn.nonneg
  exact congrArg₂ (· + ·)
    (congrArg (fun R : Read M.series A₀ =>
      (R.cost + (seeds1203 P₀ M a₀).cost + (base1163 I P₀ M t₀).cost)) h₁) h₂

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.transcript1213
#print axioms Erdos366.Skeleton.Neutral.exact1213
