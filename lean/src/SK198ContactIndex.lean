import SK198ContactRows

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
variable (b : Stage d) (a : Padded d) (w : FinPlace E)
local notation "q" => (w.resPrime.val:ℝ)

abbrev rowData198 := scalar_data (tileFamily178 d w.resPrime)
  (Erdos366.SplitDigits.incl w) (tileG182 d) (tileQ182 d)
  (tilePos182 d b) (separate182 d b w) (b.xOrd a)

omit [IsGalois ℚ E] in
theorem rowRange198 (u : ℝ) (hu : u ∈ Set.Ico (d.mesh.z 0) (q * d.mesh.z 0))
    (s : ℤ) (σ : Gal(E/ℚ)) (h : 0 < rowProfile198 d a σ (q^s*u)) :
    0 ≤ s ∧ s < (d.mesh.M:ℤ) := by
  have hp : 1 < q := by exact_mod_cast w.resPrime.property.one_lt
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast w.resPrime.property.two_le
  have pos := d.mesh.positive
  have hu' := pos.trans_le hu.1
  have active : q^s*u ∈ Set.Ico (d.mesh.z 0) (d.mesh.z d.mesh.N) := by
    by_contra hf
    exact h.ne' ((rowStep198 d a).off_grid σ (q^s*u) (by positivity) hf)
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
theorem rowIndices198 (u : ℝ) (hu : u ∈ Set.Ico (d.mesh.z 0) (q * d.mesh.z 0)) :
    let D := rowData198 d b a w
    let Q := fun (k : Fin d.mesh.M) σ => rowProfile198 d a σ (q^k.val*u)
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
    rowOrder198 d b a w z.val.2 (q^z.val.1*u) z.property
  have bnd (z : aligned D u) :=
    rowRange198 d a w u hu z.val.1 (rowG198 d b a z.val.2)
      ((active z).1.symm ▸ (active z).2)
  let e (z : aligned D u) : Fin d.mesh.M × Gal(E/ℚ) :=
    (⟨z.val.1.toNat,by have := bnd z; omega⟩,rowG198 d b a z.val.2)
  have ex (z : aligned D u) : ((e z).1.val:ℤ) = z.val.1 :=
    Int.toNat_of_nonneg (bnd z).1
  refine ⟨e,?_,fun z => Prod.ext (ex z).symm rfl,?_,?_⟩
  · intro z y he
    have hh : z.val.1 = y.val.1 := by rw [← ex z,← ex y,he]
    refine Subtype.ext (Prod.ext hh (rowPieces198 d b a w _ _ (congrArg Prod.snd he)
      _ z.property ?_))
    rw [hh]
    exact y.property
  · intro z
    unfold Q
    rw [← zpow_natCast,ex]
    exact (active z).1
  · intro k σ hk
    obtain ⟨j,hj,ht⟩ := rowTileExists198 d b a w σ (q^k.val*u) (by positivity) hk
    have hz : ((k.val:ℤ),j) ∈ aligned D u := by
      change q^(k.val:ℤ) * u ∈ (rowBands198 d b a w).active j
      rw [zpow_natCast]
      exact ht
    exact ⟨⟨_,hz⟩,Prod.ext (Fin.ext (Int.toNat_natCast k.val)) hj⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rowData198
#print axioms Erdos366.Skeleton.Neutral.rowRange198
#print axioms Erdos366.Skeleton.Neutral.rowIndices198
