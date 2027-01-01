import BZ77Shares
namespace Erdos366.DriftGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open Filter Real OAI.NumberTheory.Beal
open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.SameGate
open scoped Classical Topology

variable {β : Type}

/-- A product along an actual path. At each step the entire corresponding
closed interval is available independently of all other choices. -/
def factors (i : β) : Tree β Unit → Set ℝ
  | .leaf _ n => {p | n = i ∧ p = 1}
  | .node J _ l r => {p |
      (∃ w ∈ leftBand (rootSector l) J (rootSector r), ∃ q ∈ factors i l, p = w*q) ∨
      (∃ w ∈ rightBand (rootSector l) J (rootSector r), ∃ q ∈ factors i r, p = w*q)}

theorem path_exists {η : ℝ} {t : Tree β Unit} {i : β}
    (env : Envelopes η t) : (factors i t).Nonempty ↔ occurs i t := by
  induction t with
  | leaf J n =>
    exact ⟨fun ⟨_,p,_⟩ => p,fun hi => ⟨1,hi,rfl⟩⟩
  | node J m l r L R =>
    have s := env.1.1 _ (mid_inside (rootSector l)) _ (mid_inside J) _ (mid_inside (rootSector r))
    constructor
    · rintro ⟨_,⟨_,_,q,hq,_⟩|⟨_,_,q,hq,_⟩⟩
      · exact Or.inl ((L env.2.1).mp ⟨q,hq⟩)
      · exact Or.inr ((R env.2.2).mp ⟨q,hq⟩)
    · intro h
      rcases h with h|h
      · obtain ⟨q,hq⟩ := (L env.2.1).mpr h
        exact ⟨_,Or.inl ⟨_,s.1,q,hq,rfl⟩⟩
      · obtain ⟨q,hq⟩ := (R env.2.2).mpr h
        exact ⟨_,Or.inr ⟨_,s.2,q,hq,rfl⟩⟩

theorem extend_path {η w q : ℝ} {d : ℕ} (hw : Step η w)
    (hq : 0 < q ∧ |log (q / (1 / (2:ℝ)^d))| ≤ 40*d*η) :
    0 < w*q ∧ |log (w*q / (1 / (2:ℝ)^(d+1)))| ≤ 40*((d+1:ℕ):ℝ)*η := by
  refine ⟨mul_pos hw.1 hq.1,?_⟩
  rw [show w*q / (1 / (2:ℝ)^(d+1)) = 2*w*(q/(1/(2:ℝ)^d)) by
        rw [pow_succ];field_simp,
      log_mul (mul_pos (by norm_num) hw.1).ne'
        (div_pos hq.1 (by positivity)).ne',Nat.cast_add,Nat.cast_one]
  exact (abs_add_le _ _).trans (by linarith [hw.2,hq.2])

theorem path_bound {t : Tree β Unit} {η : ℝ} {i : β} {p : ℝ}
    (env : Envelopes η t) (sep : Separate t) (path : p ∈ factors i t) :
    0 < p ∧ |log (p / share t i)| ≤ 40*level t i*η := by
  induction t generalizing p with
  | leaf J n =>
    rw [path.2]
    simp [share,level]
  | node J m l r L R =>
    rcases path with ⟨w,hw,q,hq,rfl⟩|⟨w,hw,q,hq,rfl⟩
    · have hl := (path_exists env.2.1).mp (show (factors i l).Nonempty from ⟨q,hq⟩)
      rw [share,level,ite_eq_left hl]
      exact extend_path (env.1.2.1 w hw) (L env.2.1 sep.1 hq)
    · have hr := (path_exists env.2.2).mp (show (factors i r).Nonempty from ⟨q,hq⟩)
      have hl : ¬ occurs i l := fun h => sep.2.2 i h hr
      rw [share,level,ite_eq_right hl]
      exact extend_path (env.1.2.2 w hw) (R env.2.2 sep.2.1 hq)

/-- Downward propagation starts at J/κ in relative frequency. -/
def requested (t : Tree β Unit) (i : β) (κ : ℝ) (J : Set ℝ) : Set ℝ :=
  {v | ∃ x ∈ J, ∃ p ∈ factors i t, v = p*(x/κ)}

/-- The output marker has actual endpoints L and H. At the leaf it is
scaled by c and enlarged by ε on each side in logarithmic frequency. -/
def markerBand (κ c L H ε : ℝ) : Set ℝ :=
  Set.Icc (c*L*exp (-ε)/κ) (c*H*exp ε/κ)

theorem cover_interval {t : Tree β Unit} {i : β} {η ε κ L H : ℝ} {J : Set ℝ}
    (env : Envelopes η t) (sep : Separate t) (hg : 0 ≤ η)
    (pad : 40*depth t*η ≤ ε) (hk : 0 < κ) (hl : 0 < L) (hj : J ⊆ Set.Icc L H) :
    requested t i κ J ⊆ markerBand κ (share t i) L H ε := by
  rintro _ ⟨x,hx,p,hp,rfl⟩
  obtain ⟨u,v⟩ := hj hx
  obtain ⟨pos,bound⟩ := path_bound env sep hp
  have le : (level t i : ℝ) ≤ depth t := by exact_mod_cast level_le t i
  have b : |log (p / share t i)| ≤ ε :=
    bound.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le
      (by norm_num : (0:ℝ) ≤ 40)) hg).trans pad)
  have hc : 0 < share t i := by unfold share; positivity
  have a : share t i * exp (-ε) ≤ p := by
    rw [mul_comm,← le_div_iff₀ hc,← le_log_iff_exp_le (div_pos pos hc)]
    exact (abs_le.mp b).1
  have z : p ≤ share t i * exp ε := by
    rw [mul_comm,← div_le_iff₀ hc,← log_le_iff_le_exp (div_pos pos hc)]
    exact (abs_le.mp b).2
  rw [← mul_div_assoc]
  constructor
  · rw [mul_right_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul a u hl.le pos.le) hk.le
  · rw [mul_right_comm (share t i)]
    exact div_le_div_of_nonneg_right (mul_le_mul z v (hl.le.trans u) (by positivity)) hk.le

end
end Erdos366.DriftGate
