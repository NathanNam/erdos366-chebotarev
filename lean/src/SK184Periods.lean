import OAI.NumberTheory.Beal.NeutralSubstitution.Periods
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/- Adapted from OAI/NumberTheory/Beal/NeutralSubstitution/Periods.lean.
The selector is restricted to admissible primes. Distinct conjugates
can use unrelated sets of bands with their own bounded gaps. -/
namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open Real Filter
open scoped Topology Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

/-- A supply of allowed primes with fixed positive accuracy on log scale. -/
def supply184 (ok : Nat.Primes → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∃ p : Nat.Primes,
    ok p ∧ x ≤ log p.val ∧ log p.val ≤ x + ε

variable {ok : Nat.Primes → Prop}

/-- Two phases agree to within `δ`, modulo `L`. -/
def close184 (δ L x y : ℝ) : Prop :=
  ∃ n : ℤ, |x - y - n * L| ≤ δ

lemma addPeriod184 (hs : supply184 ok) {δ : ℝ} (hδ : 0 < δ)
    {ι : Type} [Fintype ι] (L : ι → ℝ) (hL : ∀ i, 0 < L i) (d R : ℝ) :
    ∃ p : Nat.Primes, ok p ∧ R ≤ log p.val ∧ ∀ i, close184 δ (L i) (log p.val) d := by
  have hc' := hs _ (half_pos hδ)
  have hfact (i) : Fact (0 < L i) := ⟨hL i⟩
  let a (i) : AddCircle (L i) := (1 : ℝ)
  have hrec := (mapClusterPt_zero_atTop_nsmul a).frequently
    (p := fun x => ‖x‖ < δ / 2)
    (continuous_norm.continuousAt.eventually (gt_mem_nhds <| by simpa using half_pos hδ))
  obtain ⟨n, hn, ⟨p, ho, hp, hp'⟩, hR⟩ := (hrec.and_eventually
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds (g := fun _ => d)).eventually
      (hc'.and (eventually_ge_atTop R)))).exists
  refine ⟨p, ho, hR.trans hp, fun i => ?_⟩
  have hi := (norm_le_pi_norm _ i).trans hn.le
  simp only [Pi.smul_apply, a, ← AddCircle.coe_nsmul] at hi
  rw [AddCircle.norm_eq, nsmul_eq_mul, mul_one] at hi
  exact ⟨round ((L i)⁻¹ * n), abs_le.mpr (by constructor <;> linarith [(abs_le.mp hi).1,
    (abs_le.mp hi).2])⟩

lemma mesh184 {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) :
    ∃ n : ℕ, (n : ℝ) ≤ x/d ∧ |n*d - x| ≤ d := by
  have hlo := Nat.floor_le (div_nonneg hx hd.le)
  have hhi := Nat.lt_floor_add_one (x/d)
  exact ⟨_, hlo, abs_le.mpr (by
    constructor
    · linarith [(div_lt_iff₀ hd).mp hhi]
    · linarith [(le_div_iff₀ hd).mp hlo])⟩

lemma tune184 {d δ L y t x D : ℝ} {n : ℕ}
    (hx : close184 d L x (y - t)) (hD : close184 δ L D d)
    (hδ : n * δ ≤ d) (hn : |n*d - x| ≤ d) :
    close184 (3*d) L (t + n*D) y := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨m, hm⟩ := hD
  refine ⟨k + n * m, ?_⟩
  push_cast
  calc
    _ = |(x - (y-t) - k*L) + n * (D - d - m*L) + (n*d - x)| := by congr 1; ring
    _ ≤ |x - (y-t) - k*L| + |(n:ℝ) * (D - d - m*L)| + |n*d - x| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ _ := by
      rw [abs_mul, Nat.abs_cast]
      linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)]

lemma crt184 (hs : supply184 ok) (R : ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Fin N → Nat.Primes, (∀ i, ok (P i) ∧ R ≤ log (P i).val) ∧
      ∃ T ≥ (0 : ℝ), ∀ y : Fin N → ℝ, ∃ x ∈ Set.Icc 0 T,
        ∀ i, close184 ε (log (P i).val) x (y i) := by
  induction N generalizing ε with
  | zero =>
      exact ⟨Fin.elim0, (fun i => Fin.elim0 i), 0, le_rfl, fun _ =>
        ⟨0, Set.left_mem_Icc.mpr le_rfl, fun i => Fin.elim0 i⟩⟩
  | succ N ih =>
    let d := ε / 3
    have hd : 0 < d := by unfold d; positivity
    obtain ⟨P, hP, T, hT, hc⟩ := ih hd
    let δ := d / (T/d + 1)
    obtain ⟨q, ho, hq, hq'⟩ := addPeriod184 hs (δ := δ) (by unfold δ; positivity)
      (fun i => log (P i).val) (fun _ => prime_log_pos _) d R
    let D := log q.val
    have hD : 0 < D := prime_log_pos _
    refine ⟨Fin.cons q P, ?_, D + (T/d)*D, by positivity, ?_⟩
    · simpa [Fin.forall_fin_succ] using And.intro (And.intro ho hq) hP
    intro y
    obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hD (y 0) 0).exists
    rw [zsmul_eq_mul, zero_add] at hk
    let t := y 0 + k * D
    change t ∈ Set.Ico 0 D at hk
    obtain ⟨x, hx, hxy⟩ := hc (fun i => y i.succ - t)
    obtain ⟨n, hn, hn'⟩ := mesh184 hx.1 hd
    have hnT := hn.trans (div_le_div_of_nonneg_right hx.2 hd.le)
    have hδ : (n : ℝ) * δ ≤ d := by
      unfold δ
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm _ d]
      exact mul_le_mul_of_nonneg_left (hnT.trans (lt_add_one _).le) hd.le
    refine ⟨t + n * D, ⟨add_nonneg hk.1 (by positivity),
      add_le_add hk.2.le (mul_le_mul_of_nonneg_right hnT hD.le)⟩, ?_⟩
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    constructor
    · refine ⟨k + n, ?_⟩
      dsimp [t, D]
      push_cast
      ring_nf
      simpa using hε.le
    · intro i
      rw [show ε = 3 * d by unfold d; ring]
      exact tune184 (hxy i) (hq' i) hδ hn'

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.supply184
#print axioms Erdos366.Skeleton.Neutral.close184
#print axioms Erdos366.Skeleton.Neutral.addPeriod184
#print axioms Erdos366.Skeleton.Neutral.mesh184
#print axioms Erdos366.Skeleton.Neutral.tune184
#print axioms Erdos366.Skeleton.Neutral.crt184
