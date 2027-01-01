import BQ78Finish
import Cover78
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
-- Curry
namespace Erdos366.CellGate
open MeasureTheory Module Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {I J : Type} [Fintype I] [Fintype J]

theorem rows_preserving (I J : Type) [Fintype I] [Fintype J] :
    MeasurePreserving (MeasurableEquiv.curry I J ℝ) := by
  suffices h : MeasurePreserving (MeasurableEquiv.curry I J ℝ).symm from h.symm
  refine ⟨(MeasurableEquiv.curry I J ℝ).symm.measurable,?_⟩
  symm
  rw [volume_pi]
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (MeasurableEquiv.curry I J ℝ).symm.measurable
    (MeasurableSet.univ_pi hs)]
  have eq : (MeasurableEquiv.curry I J ℝ).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => Set.univ.pi fun j => s (i,j) := by
    ext f
    simp only [Set.mem_preimage,Set.mem_univ_pi,Prod.forall]
    rfl
  rw [eq,volume_pi_pi,Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => volume_pi_pi _

def splitRows (I J : Type) [Fintype I] [Fintype J] :
    EuclideanSpace ℝ (I × J) ≃ₗ[ℝ] I → EuclideanSpace ℝ J :=
  (WithLp.linearEquiv 2 ℝ (I × J → ℝ)).trans
    ((LinearEquiv.curry ℝ ℝ I J).trans
      (LinearEquiv.piCongrRight fun _ => (WithLp.linearEquiv 2 ℝ (J → ℝ)).symm))

theorem split_volume (I J : Type) [Fintype I] [Fintype J] :
    MeasurePreserving (splitRows I J) := by
  have h := measurePreserving_pi (fun _ : I => (volume : Measure (J → ℝ)))
    (fun _ : I => (volume : Measure (EuclideanSpace ℝ J)))
    (f := fun _ => WithLp.toLp 2) (fun _ => PiLp.volume_preserving_toLp J)
  exact h.comp ((rows_preserving I J).comp (PiLp.volume_preserving_ofLp (I × J)))

theorem split_norm (x : EuclideanSpace ℝ (I × J)) :
    ‖x‖^2 = ∑ i, ‖splitRows I J x i‖^2 := by
  simp_rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  rfl

end
end Erdos366.CellGate

-- Product
namespace Erdos366.CellGate
open MeasureTheory Module Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {I J G X : Type} [Fintype I] [Fintype J] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [FiniteDimensional ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]

def copies (I : Type) [Fintype I] (B : Basis J ℝ G) :
    Basis (Σ _ : I, J) ℝ (I → G) := Pi.basis fun _ => B

omit [Fintype J] [FiniteDimensional ℝ G] in
theorem integer_rows (B : Basis J ℝ G) (T : X ≃ₗ[ℝ] I → G) (x : X) :
    x ∈ Submodule.span ℤ (Set.range ((copies I B).map T.symm)) ↔
      ∀ i, T x i ∈ Submodule.span ℤ (Set.range B) := by
  simp only [Basis.mem_span_iff_repr_mem ℤ,Basis.map_repr,LinearEquiv.trans_apply,
    LinearEquiv.symm_symm,copies,Pi.basis_repr,Sigma.forall]

omit [Fintype J] [FiniteDimensional ℝ G] in
theorem cell_rows (B : Basis J ℝ G) (T : X ≃ₗ[ℝ] I → G) :
    ZSpan.fundamentalDomain ((copies I B).map T.symm) =
      T ⁻¹' Set.univ.pi (fun _ : I => ZSpan.fundamentalDomain B) := by
  ext x
  simp only [Set.mem_preimage,Set.mem_univ_pi,ZSpan.mem_fundamentalDomain,
    Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_symm,copies,Pi.basis_repr,Sigma.forall]

omit [FiniteDimensional ℝ G] in
theorem cell_measure [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X]
    (μ : Measure X) (ν : Measure G) [SigmaFinite ν]
    (B : Basis J ℝ G) (T : X ≃ₗ[ℝ] I → G)
    (h : MeasurePreserving T μ (Measure.pi fun _ : I => ν)) :
    μ (ZSpan.fundamentalDomain ((copies I B).map T.symm)) =
      ν (ZSpan.fundamentalDomain B) ^ Fintype.card I := by
  rw [cell_rows,h.measure_preimage (MeasurableSet.univ_pi
      (fun _ => ZSpan.fundamentalDomain_measurableSet B)).nullMeasurableSet,
      Measure.pi_pi,Finset.prod_const,Finset.card_univ]

end
end Erdos366.CellGate

-- Field
namespace Erdos366.CellGate
open MeasureTheory NumberField Module Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open InfinitePlace mixedEmbedding
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]

theorem pairs_degree : 2 * nrComplexPlaces E = finrank ℚ E := by
  simpa only [IsTotallyComplex.nrRealPlaces_eq_zero,zero_add] using
    card_add_two_mul_card_eq_rank E

theorem positive_pairs : 0 < nrComplexPlaces E := by
  have a := pairs_degree E
  have b := Module.finrank_pos (R := ℚ) (M := E)
  omega

theorem paired_sum (x : E) :
    (∑ σ : E →+* ℂ, ‖σ x‖^2) =
    2 * ∑ w : {w : InfinitePlace E // IsComplex w}, (w.val x)^2 := by
  let : IsEmpty {w : InfinitePlace E // IsReal w} :=
    ⟨fun w => (not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w.val)) w.property⟩
  have eq : (∑ σ : E →+* ℂ, ‖σ x‖^2) =
      ∑ w : InfinitePlace E, (w.mult:ℝ) * (w x)^2 := by
    rw [← Finset.univ.sum_fiberwise (fun σ : E →+* ℂ => InfinitePlace.mk σ)]
    refine Finset.sum_congr rfl fun w _ => ?_
    calc
      _ = ∑ _σ ∈ Finset.univ.filter (fun σ : E →+* ℂ => InfinitePlace.mk σ = w), (w x)^2 := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        rw [← (Finset.mem_filter.mp hσ).2,InfinitePlace.apply]
      _ = _ := by rw [Finset.sum_const,card_filter_mk_eq,nsmul_eq_mul]
  rw [eq,InfinitePlace.sum_eq_sum_add_sum,Finset.sum_of_isEmpty,zero_add]
  simp only [mult_isComplex,Nat.cast_ofNat,Finset.mul_sum]

theorem field_norm (x : E) :
    (∑ σ : E →+* ℂ, ‖σ x‖^2) =
      2 * ‖(euclidean.toMixed E).symm (mixedEmbedding E x)‖^2 := by
  have : IsEmpty {w : InfinitePlace E // IsReal w} :=
    ⟨fun w => (not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w.val)) w.property⟩
  rw [paired_sum,WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
  simp only [Finset.sum_of_isEmpty,zero_add]
  apply congrArg (fun t : ℝ => 2*t)
  refine Finset.sum_congr rfl fun w _ => ?_
  exact congrArg (fun t : ℝ => t^2) (norm_embedding_eq w.val x).symm

end
end Erdos366.CellGate

-- Disc
namespace Erdos366.CellGate
open MeasureTheory NumberField Module Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open InfinitePlace mixedEmbedding

/-- The source uses the logarithm of the root discriminant. -/
def logRoot (E : Type) [Field E] [NumberField E] :=
  Real.log |(NumberField.discr E : ℝ)| / (finrank ℚ E : ℝ)

theorem change_volume (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0 < a) :
    exp (m * (log a / (2*m) - log 2)) = (2⁻¹:ℝ)^m * Real.sqrt a := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  have e : (m:ℝ) * (log a / (2*m) - log 2) = m * (-log 2) + log a / 2 := by
    field_simp
    ring
  rw [e, exp_add, exp_nat_mul, exp_neg, exp_log (by norm_num : (0:ℝ)<2)]
  congr 1
  have hh : exp (log a / 2)^2 = a := by
    rw [sq,← exp_add, add_halves,exp_log ha]
  exact (Real.sqrt_sq (Real.exp_pos _).le).symm.trans (congrArg Real.sqrt hh)

variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]

theorem single_volume :
    volume (ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis E)) =
      ENNReal.ofReal (exp (nrComplexPlaces E * (logRoot E - log 2))) := by
  let F := ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis E)
  have h : (volume F).toReal = (2⁻¹:ℝ) ^ nrComplexPlaces E * Real.sqrt |(discr E:ℝ)| := by
    have t := mixedEmbedding.covolume_integerLattice E
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _
      (mixedEmbedding.fundamentalDomain_integerLattice E),measureReal_def] at t
    exact t
  have hfin : volume F ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded
    (mixedEmbedding.latticeBasis E)).measure_lt_top.ne
  rw [logRoot,← pairs_degree E,Nat.cast_mul,Nat.cast_ofNat,
    change_volume _ (positive_pairs E) _ (abs_pos.mpr (by exact_mod_cast discr_ne_zero E)),
    ← h, ENNReal.ofReal_toReal hfin]

end
end Erdos366.CellGate

-- Frame
namespace Erdos366.CellGate
open MeasureTheory NumberField Module Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open NumberField.mixedEmbedding
variable (E : Type) [Field E] [NumberField E] (b : ℕ)

abbrev Flat := EuclideanSpace ℝ (Fin b × mixedEmbedding.index E)

def column : EuclideanSpace ℝ (mixedEmbedding.index E) ≃ₗ[ℝ] mixedSpace E :=
  (euclidean.stdOrthonormalBasis E).repr.symm.toLinearEquiv.trans
    (euclidean.toMixed E).toLinearEquiv

def frame : Flat E b ≃ₗ[ℝ] Fin b → mixedSpace E :=
  (splitRows (Fin b) (mixedEmbedding.index E)).trans
    (LinearEquiv.piCongrRight fun _ => column E)

theorem frame_preserving : MeasurePreserving (frame E b) := by
  have c : MeasurePreserving (column E) :=
    (euclidean.volumePreserving_toMixed E).comp
      (euclidean.stdOrthonormalBasis E).measurePreserving_repr_symm
  have h := measurePreserving_pi (fun _ : Fin b => (volume : Measure
      (EuclideanSpace ℝ (mixedEmbedding.index E))))
    (fun _ : Fin b => (volume : Measure (mixedSpace E)))
    (f := fun _ : Fin b => ⇑(column E)) (fun _ => c)
  exact h.comp (split_volume (Fin b) (mixedEmbedding.index E))

def lengthAt (x : mixedSpace E) := ‖(euclidean.toMixed E).symm x‖

theorem frame_norm (x : Flat E b) :
    ‖x‖^2 = ∑ i, lengthAt E (frame E b x i)^2 := by
  rw [split_norm]
  refine Finset.sum_congr rfl fun i _ => ?_
  let a := splitRows (Fin b) (mixedEmbedding.index E) x i
  change ‖a‖^2 = ‖(euclidean.toMixed E).symm ((euclidean.toMixed E)
    ((euclidean.stdOrthonormalBasis E).repr.symm a))‖^2
  rw [ContinuousLinearEquiv.symm_apply_apply, LinearIsometryEquiv.norm_map]

def repeated :=
  (copies (Fin b) (mixedEmbedding.latticeBasis E)).map (frame E b).symm

theorem frame_cell :
    volume (ZSpan.fundamentalDomain (repeated E b)) =
      volume (ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis E))^b := by
  simpa only [repeated, Fintype.card_fin] using
    cell_measure volume volume (mixedEmbedding.latticeBasis E) (frame E b) (frame_preserving E b)

end
end Erdos366.CellGate

-- Bounds
namespace Erdos366.CellGate
open MeasureTheory NumberField Module Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open InfinitePlace mixedEmbedding
variable (E : Type) [Field E] [NumberField E]

def CellBound (C : ℝ) := 0 < C ∧
  ∀ x ∈ ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis E), lengthAt E x ≤ C

theorem uniform_cell : ∃ C : ℝ, CellBound E C := by
  obtain ⟨A,h⟩ := (ZSpan.fundamentalDomain_isBounded
    (mixedEmbedding.latticeBasis E)).exists_norm_le
  let u := (euclidean.toMixed E).symm.toContinuousLinearMap
  refine ⟨max 1 (‖u‖*A),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x hx
  exact ((u.le_opNorm x).trans
    (mul_le_mul_of_nonneg_left (h x hx) (norm_nonneg u))).trans (le_max_right _ _)

theorem product_radius (b : ℕ) {C : ℝ} (hc : CellBound E C)
    (x : Flat E b) (hx : x ∈ ZSpan.fundamentalDomain (repeated E b)) :
    ‖x‖ ≤ Real.sqrt b * C := by
  rw [repeated,cell_rows] at hx
  have a : ∀ i, lengthAt E (frame E b x i) ≤ C :=
    fun i => hc.2 _ (hx i (Set.mem_univ i))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hc.1.le)).mp
  rw [frame_norm,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  refine (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (show 0 ≤ lengthAt E (frame E b x i) from norm_nonneg _) (a i) 2).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,le_refl]

variable [IsTotallyComplex E]

def halfDim (E : Type) [Field E] [NumberField E] (b : ℕ) := b * nrComplexPlaces E

theorem block_volume (b : ℕ) :
    volume (ZSpan.fundamentalDomain (repeated E b)) =
      ENNReal.ofReal (exp (halfDim E b * (logRoot E - log 2))) := by
  rw [frame_cell,single_volume,halfDim,Nat.cast_mul,mul_assoc,
    exp_nat_mul _ b, ENNReal.ofReal_pow (exp_pos _).le b]

theorem block_dimension (b : ℕ) : finrank ℝ (Flat E b) = 2 * halfDim E b := by
  unfold Flat
  rw [finrank_euclideanSpace,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_congr (mixedEmbedding.indexEquiv E),NumberField.Embeddings.card,
      ← pairs_degree E,halfDim]
  ring

end
end Erdos366.CellGate

-- Pull
namespace Erdos366.CellGate
open MeasureTheory NumberField Module Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open NumberField.mixedEmbedding Erdos366.CollisionGate
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {b : ℕ}

/-- An integer point of the repeated basis arises from a genuine vector in
the ring of integers. It has precisely twice its Euclidean squared length
when measured using all embeddings. -/
theorem pull_point (v : Flat E b)
    (hv : v ∈ Submodule.span ℤ (Set.range (repeated E b))) :
    ∃ a : Fin b → 𝓞 E, (∀ i, mixedEmbedding E (a i) = frame E b v i) ∧
      energy a = 2*‖v‖^2 := by
  rw [repeated,integer_rows] at hv
  have rep (i : Fin b) : ∃ a : 𝓞 E, mixedEmbedding E a = frame E b v i := by
    exact (mixedEmbedding.mem_span_latticeBasis E).mp (hv i)
  choose a ha using rep
  refine ⟨a,ha,?_⟩
  rw [frame_norm,Finset.mul_sum,energy]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [field_norm,ha]
  rfl

theorem pull_set (s : Finset (Flat E b)) (R : ℝ)
    (hs : ∀ v ∈ s, v ∈ Submodule.span ℤ (Set.range (repeated E b)) ∧
      ‖v‖ ≤ R / Real.sqrt 2) :
    ∃ a : Fin s.card → Fin b → 𝓞 E, Function.Injective a ∧ ∀ x, energy (a x) ≤ R^2 := by
  let e : Fin s.card ≃ ↥s := s.equivFin.symm
  choose a ha hcost using fun x => pull_point (e x).val (hs _ (e x).property).1
  refine ⟨a,?_,?_⟩
  · intro i j hij
    apply e.injective
    apply Subtype.ext
    apply (frame E b).injective
    funext l
    exact (ha i l).symm.trans (by rw [hij,ha])
  · intro x
    rw [hcost]
    have q := (le_div_iff₀ (by positivity : 0 < Real.sqrt 2)).mp (hs _ (e x).property).2
    have h := pow_le_pow_left₀ (by positivity) q 2
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_comm] at h
    exact h

end
end Erdos366.CellGate

-- Scale
namespace Erdos366.CellGate
open MeasureTheory NumberField Module Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open NumberField.InfinitePlace Erdos366.BatchGate
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]

def starWidth (b p r : ℕ) : ℝ := (r:ℝ)/b * log p

/-- Sufficient scalar conditions at the source radius, in the all-embedding norm.
The radius, separation and available excess do not depend on a choice of width H. -/
def Scales (E : Type) [Field E] [NumberField E] (C : ℝ) (b p r : ℕ) (R z t : ℝ) :=
  0 < R ∧ (2*R)^Fintype.card (E →+* ℂ) < p ∧
  π * R^2 * exp 1 = (halfDim E b : ℝ) * exp (2*starWidth b p r + logRoot E + 2*z) ∧
  2 * ((b:ℝ) * finrank ℚ E) * (Real.sqrt b * C) ≤ R / Real.sqrt 2 ∧
  log ((b:ℝ) * finrank ℚ E) + 1 + t ≤ ((b:ℝ) * finrank ℚ E)*z

theorem dim_real (b : ℕ) :
    2*(halfDim E b : ℝ) = (b:ℝ) * finrank ℚ E := by
  rw [halfDim,← pairs_degree E,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem target_exp {p b : ℕ} (r : ℕ) (hp : 0 < p) (hb : 0 < b) :
    exp (2*(halfDim E b : ℝ)*starWidth b p r) = targets E p r := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  rw [dim_real,starWidth,targets,NumberField.RingOfIntegers.rank]
  have eq : (b:ℝ) * finrank ℚ E * ((r:ℝ)/b * log p) =
      ((↑(finrank ℚ E * r):ℝ) * log p) := by
    rw [Nat.cast_mul]
    field_simp
  rw [eq,Real.exp_nat_mul,exp_log (by exact_mod_cast hp : (0:ℝ) < p)]

theorem radius_change (k R w D z : ℝ)
    (h : π * R^2 * exp 1 = k * exp (2*w + D + 2*z)) :
    π * (R / Real.sqrt 2)^2 * exp 1 = k * exp (2*w + (D - log 2) + 2*z) := by
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    show 2*w + (D - log 2) + 2*z = 2*w + D + 2*z - log 2 by ring,
    Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  linarith only [h]

end
end Erdos366.CellGate

-- Supply
namespace Erdos366.CellGate
open MeasureTheory NumberField Module Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Erdos366.BatchGate Erdos366.AlphabetVolume
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem supply {C : ℝ} (hc : CellBound E C) {b p r : ℕ}
    (hb : 0 < b) (hp : 0 < p) {R z t : ℝ} (h : Scales E C b p r R z t) :
    ∃ N, Candidates E p b N R ∧ targets E p r * Real.exp t ≤ N := by
  obtain ⟨hr,small,radius,loss,margin⟩ := h
  have hk : 0 < halfDim E b := Nat.mul_pos hb (positive_pairs E)
  have hd := block_dimension E b
  have hdim : 0 < finrank ℝ (Flat E b) := hd.symm ▸ Nat.mul_pos (by decide : 0 < 2) hk
  let : Nontrivial (Flat E b) := Module.nontrivial_of_finrank_pos hdim
  let Q := R / Real.sqrt 2
  let y := (Real.sqrt b * C) / Q
  have hq : 0 < Q := by unfold Q; positivity
  have hc' := hc.1
  have yn : 0 ≤ y := by unfold y; positivity
  have ym : 2 * (halfDim E b : ℝ) * y ≤ 1/2 := by
    unfold y
    rw [dim_real,← mul_div_assoc,div_le_iff₀ hq]
    change 2 * ((b:ℝ) * finrank ℚ E) * (Real.sqrt b * C) ≤ Q at loss
    linarith only [loss]
  have hy : y ≤ 1 := by
    have ge : (1:ℝ) ≤ halfDim E b := by exact_mod_cast hk
    nlinarith only [ym,yn,ge]
  have hs : ∀ v ∈ ZSpan.fundamentalDomain (repeated E b), ‖v‖ ≤ Q*y := by
    rw [show Q*y = Real.sqrt b * C by unfold y; field_simp]
    exact product_radius E b hc
  rw [← dim_real E b] at margin
  obtain ⟨s,sub,low⟩ := lattice_count (repeated E b) (halfDim E b) hk hd Q
    (logRoot E - log 2) (starWidth b p r) z y t hq.le hy ym
    (radius_change _ _ _ _ _ radius) hs (block_volume E b).le margin
  have pos : 0 < (s.card:ℝ) := lt_of_lt_of_le (by positivity) low
  rw [target_exp E r hp hb] at low
  exact ⟨s.card,⟨by exact_mod_cast pos,hr.le,small,pull_set s R sub⟩,low⟩

end
end Erdos366.CellGate

-- Finish
namespace Erdos366.CellGate
open MeasureTheory NumberField Module Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Erdos366.BatchGate Erdos366.RingGate Erdos366.CollisionGate
open OAI.NumberTheory.Transcendence.Arith
open Finset
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]

/-- At the quantitative scales, one actual field constant suffices for every
batch size and every family of leaves. No lattice points are supplied. -/
theorem cell_system :
    ∃ C : ℝ, CellBound E C ∧
    ∀ {β : Type} {b p : ℕ} [Fact p.Prime] (hb : 0 < b),
    ∀ (S : Finset ℕ), PrimeSet S → p ∉ S → Split E p →
    ∀ (r : β → ℕ) (R z t : β → ℝ), (∀ l, r l ≤ b) →
      (∀ l, Scales E C b p (r l) (R l) (z l) (t l)) →
    let A := baseProduct S
    let s := Places E (insert p S)
    ∃ (N : β → ℕ), (∀ l, Candidates E p b (N l) (R l) ∧
        targets E p (r l) * Real.exp (t l) ≤ N l) ∧
    ∃ (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ),
      (∀ σ : E →+* ℂ, ‖σ δ‖ ≤ (((∏ q ∈ insert p S, q^2) / 2 : ℕ) : ℝ) * mass σ) ∧
      Prepared (actual s hb δ h) ∧
      ∃ M : β → Matrix (Fin b) (Fin b) (𝓞 E), (∀ l, MatrixBounds A p (M l)) ∧
        ∀ H : β → ℕ, (∀ l, Supported A p (H l)) →
          ∃ L : β → Set (Fin b → 𝓞 E),
            Labels (actual s hb δ h) M L (fun l => lengths s (H l) p b (r l)) ∧
            ∀ l, Bounds E (H l) p b (r l) (N l) (R l) (L l) ∧
              Real.log (Nat.card ↥(L l)) =
                (b:ℝ) * Module.finrank ℤ (𝓞 E) * width (H l) p b (r l) ∧
              ∀ _ : Fintype ↥(L l), (∑ x : ↥(L l), energy x.val) ≤
                (total E (H l) p b (r l):ℝ) * limitSq E p b (H l) (R l) (t l) := by
  obtain ⟨C,hc⟩ := uniform_cell E
  refine ⟨C,hc,?_⟩
  intro β b p hp hb S hs out split r R z t hr h A s
  choose N hn using fun l => supply hc hb (Fact.out : p.Prime).pos (h l)
  obtain ⟨δ,one,size,pre,M,mb,f⟩ :=
    batch_system hb S hs out split r N R hr (fun l => (hn l).1)
  refine ⟨N,hn,δ,one,size,pre,M,mb,?_⟩
  intro H supported
  obtain ⟨L,lab,g⟩ := f H supported
  exact ⟨L,lab,fun l => ⟨(g l).1,(g l).2,(g l).1.2.2 _ (hn l).2⟩⟩

end
end Erdos366.CellGate
