import SK1209End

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


def band1210 (B : Band) (b c : ℝ) (h : ↥p → ℝ)
    (x : ∀ k, X k → M.R k) : Read M.series A₀ :=
  univ.sup fun j : ↥p =>
    (M.view (focus1204 hp j) .id 0 (B.lid 0 (h j-b) c)).read x

include hp in
theorem total1210 (B : Band) (b α β c C : ℝ) (h : ↥p → ℝ)
    (ha : |b| + 2*|α|/B.lo ≤ C) (hb : |b| + 2*|β|/B.lo ≤ C)
    (ht : ∀ j, |h j-b| + 2*|c|/B.lo ≤ C)
    (hx : ∀ j, |h j| + 2*|α+c|/B.lo ≤ C)
    (hz : ∀ j, |h j| + 2*|β-c|/B.hi ≤ C)
    (x : ∀ k, X k → M.R k) (hy : ∀ᶠ k in M.U, (A₀ k).Typed I (x k)) :
    ∀ᶠ S : ℝ in atTop, ∀ W : Read M.series A₀,
      let R := short1209 (A₀:=A₀) M hp (S^2) S b B.lo B.hi α β c h x
      let T := band1210 (A₀:=A₀) M hp B b c h x
      let D := (W ⊔ R).cost - (W ⊔ T).cost +
        ∑ j : ↥p, change1197 M j.val (h j) B.lo B.hi α β c S
      Asymptotic.const M.U (st D) = D ∧
      |st D + I.mass * (α/B.lo + β/B.hi + c*(1/B.lo-1/B.hi))| ≤
        I.mass * (48*C^2/S) := by
  have he := eventually_all.mpr fun j : ↥p =>
    compare1199 M (focus1204 hp j) hy B (h j) b α β c C ha hb (ht j)
  have hd := eventually_all.mpr fun j : ↥p =>
    integrated1197 M j.val (h j) _ _ α β c C B.pos B.lt (hx j) (hz j)
  have hm : I.mass = ∑ j : ↥p, j.val.mass := by
    rw [hp.mass]
    exact (Finset.sum_attach _ _).symm
  filter_upwards [eventually_ge_atTop (1:ℝ),he,hd] with S hS hk hv W R T D
  have hs : S ≤ S^2 := by nlinarith
  have hi : Asymptotic.const M.U (I.mass * (32*C^2/S)) =
      ∑ j : ↥p, Asymptotic.const M.U ((focus1204 hp j).J.mass * (32*C^2/S)) := by
    rw [hm,sum_mul,map_sum]
    rfl
  have hu : R.UB T (Asymptotic.const M.U (I.mass * (32*C^2/S))) := by
    rw [hi]
    exact Read.ub_finset_sup fun j _ => (hk j _ hs).1
  have hl : T.UB R (Asymptotic.const M.U (I.mass * (32*C^2/S))) := by
    rw [hi]
    exact Read.ub_finset_sup fun j _ => (hk j _ hs).2
  let m := fun j : ↥p => change1197 M j.val (h j) B.lo B.hi α β c S
  have hk₁ : Asymptotic.const M.U (st (∑ j, m j)) = ∑ j, m j := by
    rw [map_sum,map_sum]
    exact sum_congr rfl fun j _ => (hv j).1
  have hk₂ : |st (∑ j, m j) + I.mass * (α/B.lo + β/B.hi + c*(1/B.lo-1/B.hi))| ≤
      I.mass * (32*C^2/S)/2 := by
    rw [show I.mass * (32*C^2/S)/2 = I.mass * (16*C^2/S) by ring,
      hm,sum_mul,sum_mul,map_sum,← sum_add_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => (hv j).2)
  have up := sub_le_iff_le_add'.mpr (hu.sup_left W).cost
  have lo := sub_le_iff_le_add'.mpr (hl.sup_left W).cost
  rw [← neg_sub] at lo
  have h₀ := delta1200 M up lo hk₁ hk₂
  exact ⟨h₀.1,h₀.2.trans_eq (by ring)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.band1210
#print axioms Erdos366.Skeleton.Neutral.total1210
