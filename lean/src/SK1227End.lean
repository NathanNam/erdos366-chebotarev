import SK1226End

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

include hp in
theorem total1227 (B : Band) (b α β c C : ℝ) (h : ↥p → ℝ)
    (ha : |b| + 2*|α|/B.lo ≤ C) (hb : |b| + 2*|β|/B.lo ≤ C)
    (ht : ∀ j, |h j-b| + 2*|c|/B.lo ≤ C)
    (hx : ∀ j, |h j| + 2*|α+c|/B.lo ≤ C)
    (hz : ∀ j, |h j| + 2*|β-c|/B.hi ≤ C) :
    ∀ᶠ S : ℝ in atTop, ∀ (M : ScaledModel v κ)
      {X : M.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
      {A₀ : ∀ k, Env (X k)}
    (x : ∀ k, X k → M.R k), (∀ᶠ k in M.U, (A₀ k).Typed I (x k)) → ∀ W : Read M.series A₀,
      let R := short1209 (A₀:=A₀) M hp (S^2) S b B.lo B.hi α β c h x
      let T := band1210 (A₀:=A₀) M hp B b c h x
      let D := (W ⊔ R).cost - (W ⊔ T).cost +
        ∑ j : ↥p, change1197 M j.val (h j) B.lo B.hi α β c S
      Asymptotic.const M.U (st D) = D ∧
      |st D + I.mass * (α/B.lo + β/B.hi + c*(1/B.lo-1/B.hi))| ≤
        I.mass * (48*C^2/S) := by
  have he := eventually_all.mpr fun j : ↥p =>
    compare1226 (v:=v) (κ:=κ) B (h j) b α β c C ha hb (ht j)
  have hd := eventually_all.mpr fun j : ↥p =>
    integrated1226 (v:=v) (κ:=κ) (h j) _ _ α β c C B.pos B.lt (hx j) (hz j)
  have hm : I.mass = ∑ j : ↥p, j.val.mass := by
    rw [hp.mass]
    exact (Finset.sum_attach _ _).symm
  filter_upwards [eventually_ge_atTop (1:ℝ),he,hd] with S hS hk hv M X _ _ A₀ x hy W R T D
  have hs : S ≤ S^2 := by nlinarith
  have hi : Asymptotic.const M.U (I.mass * (32*C^2/S)) =
      ∑ j : ↥p, Asymptotic.const M.U ((focus1204 hp j).J.mass * (32*C^2/S)) := by
    rw [hm,sum_mul,map_sum]
    rfl
  have hu : R.UB T (Asymptotic.const M.U (I.mass * (32*C^2/S))) := by
    rw [hi]
    exact Read.ub_finset_sup fun j _ => (hk j _ hs M (focus1204 hp j) hy).1
  have hl : T.UB R (Asymptotic.const M.U (I.mass * (32*C^2/S))) := by
    rw [hi]
    exact Read.ub_finset_sup fun j _ => (hk j _ hs M (focus1204 hp j) hy).2
  let m := fun j : ↥p => change1197 M j.val (h j) B.lo B.hi α β c S
  have hk₁ : Asymptotic.const M.U (st (∑ j, m j)) = ∑ j, m j := by
    rw [map_sum,map_sum]
    exact sum_congr rfl fun j _ => (hv j M j.val).1
  have hk₂ : |st (∑ j, m j) + I.mass * (α/B.lo + β/B.hi + c*(1/B.lo-1/B.hi))| ≤
      I.mass * (32*C^2/S)/2 := by
    rw [show I.mass * (32*C^2/S)/2 = I.mass * (16*C^2/S) by ring,
      hm,sum_mul,sum_mul,map_sum,← sum_add_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => (hv j M j.val).2)
  have up := sub_le_iff_le_add'.mpr (hu.sup_left W).cost
  have lo := sub_le_iff_le_add'.mpr (hl.sup_left W).cost
  rw [← neg_sub] at lo
  have h₀ := delta1200 M up lo hk₁ hk₂
  exact ⟨h₀.1,h₀.2.trans_eq (by ring)⟩

theorem adjust1227 (hv : v.resPrime ∈ P₀) (hne : Nonempty ↥p)
    (B : Band) (b α β c q C : ℝ) (h : ↥p → ℝ)
    (ha : |b| + 2*|α|/B.lo ≤ C) (hb : |b| + 2*|β|/B.lo ≤ C)
    (ht : ∀ j, |h j-b| + 2*|c|/B.lo ≤ C)
    (hx : ∀ j, |h j| + 2*|α+c|/B.lo ≤ C)
    (hz : ∀ j, |h j| + 2*|β-c|/B.hi ≤ C) :
    ∀ᶠ S : ℝ in atTop, ∀ (M : ScaledModel v κ) (ι₀ : A →+* M.B)
      {X : M.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
      {A₀ : ∀ k, Env (X k)}
    (x : ∀ k, X k → M.R k), (∀ᶠ k in M.U, (A₀ k).Typed I (x k)) → ∀ (T : Read M.series A₀) (v₀ v₁ v₂ : ∀ k, M.R k),
    M.Val v₀ q → M.Val v₁ (c+q) → M.Val v₂ (S*B.hi+β+q) →
    let t₀ := terminal1201 (S^2) S (S^2*B.lo+α) (S*B.hi+β) q
    let a₀ := fun j => h j+S
    let Q := transcript1213 P₀ M ι₀ a₀ t₀ v₁ I (fun _ => v₂)
      (fun k z => v₀ k * x k z) (T.raise (b+S))
    let E := Q.cost - (seeds1203 P₀ M a₀).cost - (base1163 I P₀ M t₀).cost -
      debit1214 M S B h - ((T ⊔ band1210 M hp B b c h x).raise (b+S)).cost
    Asymptotic.const M.U (st E) = E ∧
      |st E + I.mass * (α/B.lo + β/B.hi + c*(1/B.lo-1/B.hi))| ≤ I.mass * (48*C^2/S) := by
  filter_upwards [total1227 (v:=v) (κ:=κ) hp B b α β c C h ha hb ht hx hz,
    eventually_gt_atTop ((q-α)/B.lo), eventually_gt_atTop (1:ℝ),
    eventually_gt_atTop (-b),eventually_all.mpr (fun j => eventually_gt_atTop |h j|)]
    with S e hs₁ hs₂ hs₃ hs₄ M ι₀ X _ _ A₀ x hy T v₀ v₁ v₂ hv₀ hv₁ hv₂ t₀ a₀ Q E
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
  have k := e M x hy T
  dsimp only at e₀ k
  unfold E debit1214
  rw [Read.cost_raise _ h₀] at e₀ ⊢
  rw [cancel1214 M _ _ _ _ _ _
    (fun j : ↥p => toll M j.val (lidCost1196 (S^2) S (h j) B.lo B.hi α β c))
    (fun j : ↥p => toll M j.val (lidCost1196 (S^2) S (h j) B.lo B.hi 0 0 0)) e₀]
  exact k

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.total1227
#print axioms Erdos366.Skeleton.Neutral.adjust1227
