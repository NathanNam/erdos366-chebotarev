import SK1232End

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


theorem exact1233 (hv : v.resPrime ∈ P₀) (hne : Nonempty ↥p)
    (B : Band) (S b α β c q : ℝ) (h : ↥p → ℝ)
    (ht : (terminal1201 (S^2) S (S^2*B.lo+α) (S*B.hi+β) q).Valid)
    (ha : ∀ j, 0 ≤ h j+S) (hh : ∀ j, h j+S < S^2+S)
    (hs : 0 < S^2+S) (hb : 0 ≤ b+S)
    (v₁ v₂ : ∀ k, M.R k) (hn : M.Val v₁ (c+q)) (hv₂ : M.Val v₂ (S*B.hi+β+q))
    (hu : M.Val u q)
    (x : ∀ k, X k → M.R k) (hx : ∀ᶠ k in M.U, (A₀ k).Typed I (x k))
    (hΓ : Γ.Assigns A₀ p₀) :
    let t₀ := terminal1201 (S^2) S (S^2*B.lo+α) (S*B.hi+β) q
    let a₀ := fun j => h j+S
    let Q := transcript1213 (A₀:=A₀) P₀ M ι₀ a₀ t₀ v₁ I (fun _ => v₂)
      (fun k z => u k * x k z) ⊥
    let Δ := Γ.shift (fun _ => up (b+S))
    let F := (Δ.prod (base M.series (env1203 (p:=p) P₀ M))).prod
      (base M.series (env1163 I P₀ M 0))
    let r := ProbeCalculus.Internal.grid (ProbeCalculus.Internal.grid p₀
      (fun k => @id (space1203 (p:=p) P₀ M k))) (fun k => @id (vec1163 P₀ M 0 k))
    F.eval Q r = Γ.eval (short1209 (A₀:=A₀) M hp (S^2) S b B.lo B.hi α β c h x) p₀ +
      (seeds1203 P₀ M a₀).cost + (base1163 I P₀ M t₀).cost +
        ∑ j : ↥p, toll M j.val (lidCost1196 (S^2) S (h j) B.lo B.hi α β c) := by
  intro t₀ a₀ Q Δ F r
  have hy : ∀ᶠ k in M.U, (A₀ k).Typed I (fun z => u k * x k z) :=
    hx.mono fun k hh' => hh'.post (fun z => u k * z)
  have hf : Δ.At (fun _ => up (b+S)) p₀ := by
    unfold Δ
    rw [at_shift,sub_self]
    exact hΓ.2
  have hΔ : Δ.Assigns A₀ p₀ := ⟨hΓ.1,hf.cool (.of_forall fun _ _ => by simp [hb])⟩
  have hb₀ : (⊥ : Read M.series A₀).left (env1203 (p:=p) P₀ M) = ⊥ :=
    Read.comap_bot (.of_forall fun _ => Env.local_fst)
  dsimp only [Q,transcript1213]
  rw [hb₀,bot_sup_eq]
  refine (two1208 P₀ M ι₀ a₀ (c+q) t₀ hp v₁ hv hne ht ha hh hn
    (fun _ => hs) (fun _ => v₂) (fun _ => hv₂) _ hy hΔ).trans ?_
  have h₁ := shifted1231 M hp u (S^2) S b B.lo B.hi α β c q h ht ha hn.nonneg hb hu x hx hΓ
  have h₂ := jointBill1207 M hp (S^2) S B.lo B.hi α β c q h ht ha hn.nonneg
  exact congrArg₂ (· + ·)
    (congrArg (fun R : Asymptotic M.U =>
      (R + (seeds1203 P₀ M a₀).cost + (base1163 I P₀ M t₀).cost)) h₁) h₂


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.exact1233
