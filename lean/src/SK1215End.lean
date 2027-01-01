import SK1214End
import SK1169Read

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

open WindowPrice 
variable {Y : Type} [Finite Y] [Nonempty Y] {A₀ : Env Y} (w v' : Win K A₀)
theorem allowance1215 (B : Band) {p : Finset Sector} (h : ↥p → ℝ)
    (b α β c : ℝ) :
    ∃ C : ℝ, (|b| + 2*|α|/B.lo ≤ C) ∧ (|b| + 2*|β|/B.lo ≤ C) ∧
      (∀ j, |h j-b| + 2*|c|/B.lo ≤ C) ∧
      (∀ j, |h j| + 2*|α+c|/B.lo ≤ C) ∧
      (∀ j, |h j| + 2*|β-c|/B.hi ≤ C) := by
  obtain ⟨C,hC⟩ := (Set.finite_range fun j => |h j|).bddAbove
  have he (j) : |h j| ≤ C := hC (Set.mem_range_self j)
  let v := max (|b|+2*|α|/B.lo) (|b|+2*|β|/B.lo)
  let w := max (C+2*|α+c|/B.lo) (C+2*|β-c|/B.hi)
  refine ⟨max (max v w) (C+|b|+2*|c|/B.lo),?_,?_,?_,?_,?_⟩
  · exact ((le_max_left ..).trans (le_max_left ..)).trans (le_max_left ..)
  · exact ((le_max_right ..).trans (le_max_left ..)).trans (le_max_left ..)
  · exact fun j => (add_le_add ((abs_sub _ _).trans (add_le_add (he j) le_rfl))
      le_rfl).trans (le_max_right ..)
  · intro j
    exact (add_le_add (he j) le_rfl).trans
      (((le_max_left ..).trans (le_max_right ..)).trans (le_max_left ..))
  intro j
  exact (add_le_add (he j) le_rfl).trans
    (((le_max_right ..).trans (le_max_right ..)).trans (le_max_left ..))

theorem ordinary1215 (hv : v.resPrime ∈ P₀) (B : Band) (h b off α β s q : ℝ)
    (hc : v'.cut = w.cut)
    (hx : ∀ z, (v'.x z:K) / (v'.d:K) = (w.x z:K) / (w.d:K))
    (ho : off + 2*|v'.slope v κ+s|/B.lo ≤ b)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ S : ℝ in atTop, ∀ (T : Read M.series (fun _ => A₀)) (u u₁ u₂ : ∀ k, M.R k),
    M.Val u q → M.Val u₁ (v'.slope v κ+s+q) → M.Val u₂ (S*B.hi+β+q) →
    let c := v'.slope v κ+s
    let t₀ := terminal1201 (S^2) S (S^2*B.lo+α) (S*B.hi+β) q
    let h₀ := tops1211 v'.cut h off
    let a₀ := fun j => h₀ j+S
    let Q := transcript1213 P₀ M ι₀ a₀ t₀ u₁ v'.cut.I (fun _ => u₂)
      (fun k z => u k * M.glob k (v'.x z)) (T.raise (b+S))
    let E := Q.cost - (seeds1203 P₀ M a₀).cost - (base1163 v'.cut.I P₀ M t₀).cost -
      debit1214 M S B h₀ - ((T ⊔ w.read M B (h-b) (w.slope v κ+s)).raise (b+S)).cost
    Asymptotic.const M.U (st E) = E ∧
      |st E + w.cut.I.mass * (α/B.lo + β/B.hi + c*(1/B.lo-1/B.hi))| ≤ ε := by
  obtain ⟨C,ha,hb,ht,hu,hz⟩ :=
    allowance1215 B (tops1211 v'.cut h off) b α β (v'.slope v κ+s)
  have hy := adjust1214 P₀ M ι₀ v'.cut.partition_parts hv ⟨⟨_,v'.cut.mem_parts⟩⟩
    B b α β (v'.slope v κ+s) q C _ ha hb ht hu hz _ (Win.glob_typed (L:=M) v')
  have hm := congrArg (fun J : Cut => J.I.mass) hc
  filter_upwards [hy,eventually_gt_atTop (0:ℝ),
    eventually_gt_atTop (w.cut.I.mass * (48*C^2) / ε)] with S e hs he T u u₁ u₂ h₁ h₂ h₃
  specialize e T u u₁ u₂ h₁ h₂ h₃
  dsimp only at e ⊢
  rw [target1211 M v' B b _ h off _ le_rfl ho,
      reclear1169 M w v' hc hx,hm] at e
  refine ⟨e.1,e.2.trans ?_⟩
  rw [← mul_div_assoc,div_le_iff₀ hs,mul_comm ε S]
  exact ((div_lt_iff₀ hε).mp he).le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.allowance1215
#print axioms Erdos366.Skeleton.Neutral.ordinary1215
