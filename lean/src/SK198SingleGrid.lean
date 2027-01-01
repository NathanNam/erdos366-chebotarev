import SK198SingleBand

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Layer Erdos366.Transport Erdos366.Cells Erdos366.Fibres
open OAI.NumberTheory.Beal.Jets
variable (s₀ : S) (w : FinPlace E)
local notation "q" => (w.resPrime.val:ℝ)

omit [IsGalois ℚ E] in
theorem singleRange198 (u : ℝ) (hu : u ∈ Set.Ico (d.mesh.z 0) (q * d.mesh.z 0))
    (s : ℤ) (σ : Gal(E/ℚ)) (h : 0 < d.scalar s₀ σ (q^s*u)) :
    0 ≤ s ∧ s < (d.mesh.M:ℤ) := by
  have hp : 1 < q := by exact_mod_cast w.resPrime.property.one_lt
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast w.resPrime.property.two_le
  have pos := d.mesh.positive
  have hu' := pos.trans_le hu.1
  have active : q^s*u ∈ Set.Ico (d.mesh.z 0) (d.mesh.z d.mesh.N) := by
    by_contra hf
    exact h.ne' ((d.scalarStep s₀).off_grid σ (q^s*u) (by positivity) hf)
  constructor
  · by_contra! hn
    have aux : q^s ≤ q^(-1:ℤ) := (zpow_right_strictMono₀ hp).monotone (by omega)
    have hlt : q^s*u < d.mesh.z 0 := by
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right aux hu'.le)
      rw [zpow_neg_one,inv_mul_lt_iff₀ (zero_lt_one.trans hp)]
      exact hu.2
    exact hlt.not_ge active.1
  · by_contra! hn
    have aux : (2:ℝ)^d.mesh.M ≤ q^s := by
      refine (pow_le_pow_left₀ (by norm_num) h2 d.mesh.M).trans ?_
      rw [← zpow_natCast]
      exact (zpow_right_strictMono₀ hp).monotone hn
    apply active.2.not_ge
    refine d.mesh.covers.trans ?_
    rw [mul_comm]
    exact mul_le_mul aux hu.1 pos.le (by positivity)

open Global366.RealLocal

/-- The scalar profile retains both the integer shift and the actual
branch. It also retains the order of each slot, including repeated marks. -/
theorem singleIndices198 (u : ℝ) (hu : u ∈ Set.Ico (d.mesh.z 0) (q * d.mesh.z 0)) :
    let D := singleData198 d s₀ w
    let Q := fun (k : Fin d.mesh.M) σ => d.scalar s₀ σ (q^k.val*u)
    ∃ e : aligned D u → Fin d.mesh.M × Gal(E/ℚ),
      Function.Injective e ∧
      (∀ z, slots D u z = (((e z).1.val:ℤ), atBranch (p := w.resPrime) (K := E)
        ⟨w,rfl⟩ (e z).2)) ∧
      (∀ z, Q (e z).1 (e z).2 = orders D u z) ∧
      ∀ k σ, 0 < Q k σ → ∃ z, e z = (k,σ) := by
  intro D Q
  have hp : 0 < q := by exact_mod_cast w.resPrime.property.pos
  have hu' := d.mesh.positive.trans_le hu.1
  have active (z : aligned D u) :=
    singleOrder198 d s₀ w z.val.2 (q^z.val.1*u) z.property
  have bnd (z : aligned D u) :=
    singleRange198 d s₀ w u hu z.val.1 (singleG198 d s₀ z.val.2)
      ((active z).1.symm ▸ (active z).2)
  let e (z : aligned D u) : Fin d.mesh.M × Gal(E/ℚ) :=
    (⟨z.val.1.toNat,by have := bnd z; omega⟩,singleG198 d s₀ z.val.2)
  have ex (z : aligned D u) : ((e z).1.val:ℤ) = z.val.1 :=
    Int.toNat_of_nonneg (bnd z).1
  refine ⟨e,?_,fun z => Prod.ext (ex z).symm rfl,?_,?_⟩
  · intro z y he
    have hh : z.val.1 = y.val.1 := by rw [← ex z,← ex y,he]
    refine Subtype.ext (Prod.ext hh (singlePieces198 d s₀ w _ _ (congrArg Prod.snd he)
      _ z.property ?_))
    rw [hh]
    exact y.property
  · intro z
    unfold Q
    rw [← zpow_natCast,ex]
    exact (active z).1
  · intro k σ hk
    obtain ⟨j,hj,ht⟩ := singleExists198 d s₀ w σ (q^k.val*u) (by positivity) hk
    have hz : ((k.val:ℤ),j) ∈ aligned D u := by
      change q^(k.val:ℤ) * u ∈ (singleBands198 d s₀ w).active j
      rw [zpow_natCast]
      exact ht
    exact ⟨⟨_,hz⟩,Prod.ext (Fin.ext (Int.toNat_natCast k.val)) hj⟩

/-- Unnormalized contact at a frequency of the mesh's base interval. -/
theorem singlePoint198 (u : ℝ) (hu : u ∈ Set.Ico (d.mesh.z 0) (q * d.mesh.z 0)) :
    cost (singleData198 d s₀ w) (LinearEquiv.refl _ _) 0 u =
      Real.log q * fullFn d.mesh.M (p := w.resPrime) (K := E) ⟨w,rfl⟩
        (d.scalar s₀) u := by
  let D := singleData198 d s₀ w
  let := (aligned_finite D u).fintype
  obtain ⟨e,hin,he,hr,hs⟩ := singleIndices198 d s₀ w u hu
  rw [Erdos366.Embedding.point_contact D (fun _ _ => by
    simp [D,data,Erdos366.Scalar.ones])]
  unfold Erdos366.Embedding.contactSum
  refine Eq.trans (Erdos366.Embedding.unordered_eq (slots D u) (orders D u)
    (fun j => (Fintype.equivFin (aligned D u) j).val)
    (Fin.val_injective.comp (Fintype.equivFin _).injective)) ?_
  exact contactGrid198 (p := w.resPrime) (E := E) ⟨w,rfl⟩
    (fun (k : Fin d.mesh.M) σ => d.scalar s₀ σ (q^k.val*u))
    (slots D u) (orders D u) e hin he hr hs

open MeasureTheory

/-- The scalar cost integrated on the source interval is exactly the
contact term on the mesh, with no choice of normalization for the block. -/
theorem singleCost198 (p : Nat.Primes) (v : PPlace E p.val) :
    (∫ u in Erdos366.Cells.base v.val.resPrime,
      cost (singleData198 d s₀ v.val) (LinearEquiv.refl _ _) 0 u / u^2) =
    fullContactAt (d.mesh.z 0) d.mesh.M v (d.scalar s₀) := by
  obtain ⟨w,hw⟩ := v
  have hp : p = w.resPrime := Subtype.ext hw.symm
  subst p
  let D := singleData198 d s₀ w
  have hh := Erdos366.Transport.base_band D (LinearEquiv.refl _ _) 0
      (Erdos366.Scalar.trivial_flag w.resPrime E)
      1 (d.mesh.z 0) one_pos d.mesh.positive
  rw [mul_one] at hh
  refine hh.trans ?_
  unfold fullContactAt
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ico
  intro u hu
  change cost D (LinearEquiv.refl _ _) 0 u / u^2 = _
  rw [singlePoint198 d s₀ w u hu, mul_div_assoc]

variable {α β : Type} {p : Nat.Primes}

omit [IsGalois ℚ E] [NumberField E] in
theorem singleInj198 (τ : α → Erdos366.Layer.Slot p E) (c : α → Fin 1 → E)
    (hc : Independent τ c) (hone : ∀ i k, c i k = 1) : Function.Injective τ := by
  intro i j hij
  let a : {x // τ x = τ j} := ⟨i,hij⟩
  let b : {x // τ x = τ j} := ⟨j,rfl⟩
  have h : c a.val = c b.val := funext fun k => (hone _ k).trans (hone _ k).symm
  have e : a = b := (hc j).injective h
  exact congrArg Subtype.val e

theorem singlePairs198 [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (τ : α → Erdos366.Layer.Slot p E) (r : α → ℕ)
    (σ : β → Erdos366.Layer.Slot p E) (m : β → ℕ) (e : α ≃ β)
    (hτ : ∀ i, τ i = σ (e i)) (hr : ∀ i, r i = m (e i)) :
    pairs τ r = pairs σ m := by
  unfold pairs dots
  congr 1
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [hr i]
  congr 1
  refine Fintype.sum_equiv e _ _ fun j => ?_
  by_cases h : j = i
  · subst j; simp [edge]
  · rw [edge,edge,ite_eq_right h,ite_eq_right (e.injective.ne h),hτ,hτ,hr]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.singleRange198
#print axioms Erdos366.Skeleton.Neutral.singleIndices198
#print axioms Erdos366.Skeleton.Neutral.singlePoint198
#print axioms Erdos366.Skeleton.Neutral.singleCost198
#print axioms Erdos366.Skeleton.Neutral.singleInj198
#print axioms Erdos366.Skeleton.Neutral.singlePairs198
