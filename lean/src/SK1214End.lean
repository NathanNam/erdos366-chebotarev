import SK1213End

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


def debit1214 (S : ℝ) (B : Band) (h : ↥p → ℝ) :=
  ∑ j : ↥p, toll M j.val (lidCost1196 (S^2) S (h j) B.lo B.hi 0 0 0)

theorem cancel1214 (V U R G H d : Asymptotic M.U) (f g : ↥p → Asymptotic M.U)
    (e : V = R + d + G + H + ∑ j, f j) :
    V - G - H - (∑ j, g j) - (U+d) = R-U + ∑ j, (f j - g j) := by
  rw [e,Finset.sum_sub_distrib]
  abel

theorem adjust1214 (hv : v.resPrime ∈ P₀) (hne : Nonempty ↥p)
    (B : Band) (b α β c q C : ℝ) (h : ↥p → ℝ)
    (ha : |b| + 2*|α|/B.lo ≤ C) (hb : |b| + 2*|β|/B.lo ≤ C)
    (ht : ∀ j, |h j-b| + 2*|c|/B.lo ≤ C)
    (hx : ∀ j, |h j| + 2*|α+c|/B.lo ≤ C)
    (hz : ∀ j, |h j| + 2*|β-c|/B.hi ≤ C)
    (x : ∀ k, X k → M.R k) (hy : ∀ᶠ k in M.U, (A₀ k).Typed I (x k)) :
    ∀ᶠ S : ℝ in atTop, ∀ (T : Read M.series A₀) (v₀ v₁ v₂ : ∀ k, M.R k),
    M.Val v₀ q → M.Val v₁ (c+q) → M.Val v₂ (S*B.hi+β+q) →
    let t₀ := terminal1201 (S^2) S (S^2*B.lo+α) (S*B.hi+β) q
    let a₀ := fun j => h j+S
    let Q := transcript1213 P₀ M ι₀ a₀ t₀ v₁ I (fun _ => v₂)
      (fun k z => v₀ k * x k z) (T.raise (b+S))
    let E := Q.cost - (seeds1203 P₀ M a₀).cost - (base1163 I P₀ M t₀).cost -
      debit1214 M S B h - ((T ⊔ band1210 M hp B b c h x).raise (b+S)).cost
    Asymptotic.const M.U (st E) = E ∧
      |st E + I.mass * (α/B.lo + β/B.hi + c*(1/B.lo-1/B.hi))| ≤ I.mass * (48*C^2/S) := by
  filter_upwards [total1210 M hp B b α β c C h ha hb ht hx hz x hy,
    eventually_gt_atTop ((q-α)/B.lo), eventually_gt_atTop (1:ℝ),
    eventually_gt_atTop (-b),eventually_all.mpr (fun j => eventually_gt_atTop |h j|)]
    with S e hs₁ hs₂ hs₃ hs₄ T v₀ v₁ v₂ hv₀ hv₁ hv₂ t₀ a₀ Q E
  have hs : S ≤ S^2 := by nlinarith
  have hs' : 0 < S^2+S := by linarith
  have h₀ : 0 ≤ b+S := by linarith
  have he : t₀.Valid := by
    refine ⟨?_,fun _ => le_rfl,fun _ => hv₂.nonneg⟩
    change 0 < S^2*B.lo+α-q
    linarith only [(div_lt_iff₀ B.pos).mp (hs₁.trans_le hs)]
  have e₀ := exact1213 P₀ M ι₀ hp v₀ hv hne B S b α β c q h he
    (fun j => by linarith only [(abs_lt.mp (hs₄ j)).1])
    (fun j => by linarith only [(abs_lt.mp (hs₄ j)).2,hs]) hs' h₀ v₁ v₂ hv₁ hv₂ hv₀ x hy T
  have k := e T
  dsimp only at e₀ k
  unfold E debit1214
  rw [Read.cost_raise _ h₀] at e₀ ⊢
  rw [cancel1214 M _ _ _ _ _ _
    (fun j : ↥p => toll M j.val (lidCost1196 (S^2) S (h j) B.lo B.hi α β c))
    (fun j : ↥p => toll M j.val (lidCost1196 (S^2) S (h j) B.lo B.hi 0 0 0)) e₀]
  exact k

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.debit1214
#print axioms Erdos366.Skeleton.Neutral.cancel1214
#print axioms Erdos366.Skeleton.Neutral.adjust1214
