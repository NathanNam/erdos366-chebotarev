import SK201Sheet
import OAI.NumberTheory.Transcendence.Arith.Place.Value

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



open Erdos366.Skeleton.ShortRows

omit [IsGalois ℚ E] in
/-- At one finite place the closed unit ball is open. Hence the same
choice of ground-field coefficients preserves all finitely many closed
unit inequalities, even if some hold at equality in the completion. -/
theorem simultaneous211 {p : ℕ} (v : PPlace E p) {I J : Type} [Finite I] [Finite J]
    (z : I → v.place.Completion) (f : J → (I → v.place.Completion) → v.place.Completion)
    (hf : ∀ j, Continuous (f j)) (hz : ∀ i, ‖z i‖ ≤ 1) (hr : ∀ j, ‖f j z‖ ≤ 1) :
    ∃ c : I → E, (∀ i, v.val.abv (c i) ≤ 1) ∧
      ∀ j, ‖f j (fun i => algebraMap E v.place.Completion (c i))‖ ≤ 1 := by
  have op : IsOpen {x : v.place.Completion | ‖x‖ ≤ 1} := by
    simpa only [Metric.closedBall, dist_zero_right] using
      (IsUltrametricDist.isOpen_closedBall (0 : v.place.Completion) one_ne_zero)
  have hb (g : (I → v.place.Completion) → v.place.Completion)
      (hg : Continuous g) (hu : ‖g z‖ ≤ 1) : ∀ᶠ y in 𝓝 z, ‖g y‖ ≤ 1 :=
    hg.continuousAt.eventually (op.mem_nhds hu)
  have hh : ∀ᶠ y in 𝓝 z, (∀ i, ‖y i‖ ≤ 1) ∧ (∀ j, ‖f j y‖ ≤ 1) :=
    (eventually_all.mpr fun i => hb (fun y => y i) (continuous_apply i) (hz i)).and
      (eventually_all.mpr fun j => hb (f j) (hf j) (hr j))
  have hd : DenseRange (fun c : I → E => fun i => algebraMap E v.place.Completion (c i)) :=
    DenseRange.piMap fun _ => v.place.denseRange_algebraMap
  obtain ⟨c,hc,hf'⟩ := hd.mem_nhds (x := z)
    (s := {y : I → v.place.Completion | (∀ i, ‖y i‖ ≤ 1) ∧ ∀ j, ‖f j y‖ ≤ 1}) hh
  exact ⟨c,fun i => by simpa only [Place.norm_algebraMap, PPlace.abv_place] using hc i,hf'⟩

omit [IsGalois ℚ E] in
/-- Recover the resonant reading over E, with the original row orders
and the Frobenius correction at this place. The witness is simultaneous
in the residual coordinates, not chosen one coordinate at a time. -/
theorem approx211 (T : Family E) (D : Mesh) (h : Option S) (σ : Gal(E/ℚ)) (s ρ : ℝ)
    (p : Nat.Primes) (v : PPlace E p.val) (χ : Idx n h → E)
    (hl : localRows d T D h σ s ρ p v χ) {m : ℕ} (hm : ShortRows.resonant D s ρ p m) :
    let g := (frob v.val)⁻¹ * σ
    let u := (D.z m + D.z (m+1))/2
    let q := orders d h g u
    ∃ c : Idx n h → E, (∀ i, v.val.abv (c i) ≤ 1) ∧
      ∀ j, v.val.abv (χ j - ∑ i, if q i = 0 then 0 else
        c i * σ (d.rows.finalRows g u (column n h i) (column n h j)) /
          (p.val : E)^(q i)) ≤ 1 := by
  intro g u q
  obtain ⟨z,hz,hr⟩ := hl.2.1 m hm
  let A := algebraMap E v.place.Completion
  let f (j : Idx n h) (y : Idx n h → v.place.Completion) :=
    A (χ j) - ∑ i, if q i = 0 then 0 else
      y i * A (σ (d.rows.finalRows g u (column n h i) (column n h j))) /
        (p.val : v.place.Completion)^(q i)
  have hf (j : Idx n h) : Continuous (f j) := by
    refine continuous_const.sub (continuous_finsetSum _ fun i _ => ?_)
    by_cases hq : q i = 0
    · simp only [hq, ite_true]
      exact continuous_const
    · simp only [hq, ite_false]
      exact ((continuous_apply i).mul continuous_const).div_const _
  obtain ⟨c,hc,he⟩ := simultaneous211 v z f hf hz hr
  refine ⟨c,hc,fun j => ?_⟩
  rw [← PPlace.abv_place v, ← Place.norm_algebraMap]
  simp only [map_sub,map_sum,apply_ite (algebraMap E v.place.Completion),map_zero,
    map_div₀,map_mul,map_pow,map_natCast]
  exact he j

/-- A complete sheet row as a regular residual plus a pole for each
active order. Inactive coefficients vanish on the original full index. -/
theorem sheet211 (b : Stage d) (h : Option S) (σ : Gal(E/ℚ)) (η ρ : ℝ) (l : ℕ)
    (R : Sheet201 E (Idx n h)) (p : Nat.Primes) (v : PPlace E p.val)
    (hR : shortSheet201 d b h σ η ρ l R) (i : Idx n h) {m : ℕ}
    (hm : ShortRows.resonant d.mesh (ρ^l) ρ p m) :
    let g := (frob v.val)⁻¹ * σ
    let u := (d.mesh.z m + d.mesh.z (m+1))/2
    let q := orders d h g u
    ∃ e c : Idx n h → E, (∀ j, v.val.abv (e j) ≤ 1) ∧
      (∀ k, q k = 0 → c k = 0) ∧ (∀ k, v.val.abv (c k) ≤ (p.val:ℝ)^(q k)) ∧
      ∀ j, R.χ i j = e j + ∑ k, c k * σ (d.rows.finalRows g u (column n h k) (column n h j)) := by
  intro g u q
  obtain ⟨a,ha,he⟩ := approx211 d b.family d.mesh h σ (ρ^l) ρ p v (R.χ i)
    ((hR i).2.1 p v) hm
  let c (k : Idx n h) := if q k = 0 then 0 else a k / (p.val:E)^(q k)
  let e (j : Idx n h) := R.χ i j - ∑ k, c k *
    σ (d.rows.finalRows g u (column n h k) (column n h j))
  refine ⟨e,c,?_,fun k hk => by simp [c,hk],?_,fun _ => (sub_add_cancel ..).symm⟩
  · intro j
    unfold e
    refine le_trans (le_of_eq (congrArg v.val.abv (congrArg (R.χ i j - ·) ?_))) (he j)
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold c
    rw [ite_mul,zero_mul,div_mul_eq_mul_div]
  · intro k
    have hp : v.val.abv (p.val:E) = (p.val:ℝ)⁻¹ := by
      simpa only [v.property] using v.val.abv_resPrime
    unfold c
    split
    · rw [map_zero]
      positivity
    rw [map_div₀,map_pow,hp,inv_pow,div_inv_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (ha k)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.simultaneous211
#print axioms Erdos366.Skeleton.Neutral.approx211
#print axioms Erdos366.Skeleton.Neutral.sheet211
