import SK1166Channels
import SK959End
import SK967End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
set_option maxHeartbeats 6500000
set_option maxRecDepth 42000
variable {N : ℕ} {S B r : ℝ}

/- Spectral 3792–3804. B bounds both tap deficit and step error. -/
theorem step1166 {x d l : ℝ} (hr : 0 < r) (hd : S ≤ d)
    (he : |x - (d - d*l/r)| ≤ B) (ho : 2*B*r < S*|r-l|) :
    (l ≤ r → B ≤ x) ∧ (r ≤ l → x ≤ -B) := by
  obtain ⟨he₁,he₂⟩ := abs_le.mp he
  have h := ho.trans_le (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
  constructor
  · intro hl
    rw [abs_of_nonneg (sub_nonneg.mpr hl)] at h
    have hu : d*l/r ≤ d-2*B := (div_le_iff₀ hr).mpr (by linarith only [h])
    linarith only [hu,he₁]
  · intro hl
    rw [abs_of_nonpos (sub_nonpos.mpr hl)] at h
    have hu : d+2*B ≤ d*l/r := (le_div_iff₀ hr).mpr (by linarith only [h])
    linarith only [hu,he₂]

theorem away1166 {l : Fin (N+1) → ℝ} (hb : 0 ≤ B)
    (ho : ¬ ∃ i, S*|r-l i| ≤ 2*B*r) (hl : StrictMono l)
    (x d : Fin (N+1) → ℝ) (g : ℝ) (hr : 0 < r)
    (hd : ∀ i, S ≤ d i)
    (he : ∀ i, |(before961 x g i - x i) - (d i - d i*l i/r)| ≤ B)
    (k : Fin N) (hk : r ∈ Set.Ico (l k.castSucc) (l k.succ)) :
    x k.castSucc ≤ g ∧ ∀ i, i ≠ k.castSucc → x k.castSucc + B ≤ x i := by
  have st (i) := step1166 hr (hd i) (he i) (lt_of_not_ge fun h => ho ⟨i,h⟩)
  have left (j : Fin (N+1)) : j ≤ k.castSucc → x k.castSucc ≤ x j := by
    induction j using Fin.reverseInduction with
    | last => intro h; simp only [Fin.le_def,Fin.val_last,Fin.val_castSucc] at *; omega
    | cast i ih =>
      intro hj
      rcases hj.eq_or_lt with h|h
      · exact le_of_eq (congrArg x h.symm)
      have hk' : i.succ ≤ k.castSucc := by simp only [Fin.le_def,Fin.lt_def,Fin.val_succ,Fin.val_castSucc] at *; omega
      have hp := (st i.succ).1 ((hl.monotone hk').trans hk.1)
      rw [before961,Fin.cases_succ] at hp
      exact (ih hk').trans (by linarith only [hp,hb])
  have right (j : Fin (N+1)) : k.castSucc ≤ j → x k.castSucc ≤ x j := by
    induction j using Fin.induction with
    | zero =>
      intro h
      exact le_of_eq (congrArg x (le_antisymm h (Fin.zero_le _)))
    | succ i ih =>
      intro hj
      rcases hj.eq_or_lt with h|h
      · exact le_of_eq (congrArg x h)
      have h' : k.castSucc ≤ i.castSucc := by simp only [Fin.le_def,Fin.lt_def,Fin.val_succ,Fin.val_castSucc] at *; omega
      have hp := (st i.succ).2 (hk.2.le.trans (hl.monotone (by simp only [Fin.le_def,Fin.lt_def,Fin.val_succ,Fin.val_castSucc] at *; omega)))
      rw [before961,Fin.cases_succ] at hp
      exact (ih h').trans (by linarith only [hp,hb])
  constructor
  · have hp := (st 0).1 ((hl.monotone (Fin.zero_le _)).trans hk.1)
    rw [before961,Fin.cases_zero] at hp
    exact (left 0 (Fin.zero_le _)).trans (by linarith only [hp,hb])
  intro i hi
  rcases lt_or_gt_of_ne hi with hi|hi
  · cases i using Fin.lastCases with
    | last => simp only [Fin.le_def,Fin.lt_def,Fin.val_last,Fin.val_castSucc] at *; omega
    | cast j =>
      have hj : j.succ ≤ k.castSucc := by simp only [Fin.le_def,Fin.lt_def,Fin.val_succ,Fin.val_castSucc] at *; omega
      have hp := (st j.succ).1 ((hl.monotone hj).trans hk.1)
      rw [before961,Fin.cases_succ] at hp
      linarith only [left _ hj,hp]
  · cases i using Fin.cases with
    | zero => simp only [Fin.le_def,Fin.lt_def,Fin.val_castSucc,Fin.val_zero] at *; omega
    | succ j =>
      have hj : k.castSucc ≤ j.castSucc := by simp only [Fin.le_def,Fin.lt_def,Fin.val_succ,Fin.val_castSucc] at *; omega
      have hp := (st j.succ).2 (hk.2.le.trans (hl.monotone (by simp only [Fin.le_def,Fin.lt_def,Fin.val_succ,Fin.val_castSucc] at *; omega)))
      rw [before961,Fin.cases_succ] at hp
      linarith only [right _ hj,hp]

theorem strip1166 {l : Fin (N+1) → ℝ} (hb : 0 ≤ B)
    (h : ∃ i, S*|r-l i| ≤ 2*B*r) : B ≤ stripSum958 S (2*B) l r := by
  obtain ⟨i,hi⟩ := h
  have hn : 0 ≤ 2*B := by positivity
  have hm := single_le_sum (s:=univ) (f:=fun i => strip953 S (2*B) (l i) r)
    (fun _ _ => nonneg953 hn ..) (mem_univ i)
  refine le_trans ?_ hm
  rw [strip953,ite_eq_left hi]
  linarith only [hb]

section
open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
set_option maxHeartbeats 6500000
set_option maxRecDepth 42000
variable {N : ℕ} {S B r : ℝ}
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
    {κ : ℝ} {M : ScaledModel v κ} [WindowLaws M] {I : Sector}
    {c : Sensor.Curve N} {p : Sensor.Port N} {l : Fin (N+1) → ℝ}
open WindowPrice.Mux.Schedule.Run

structure Margins1166 (c : Sensor.Curve N) (p : Sensor.Port N)
    (l : Fin (N+1) → ℝ) (S B : ℝ) : Prop where
  cv : c.Valid
  pv : p.Valid
  pos : ∀ j, 0 < l j
  order : StrictMono l
  same : ∀ j, p.slope j = c.slope j.castSucc
  reserve : ∀ j, c.level j.castSucc ≤ p.level j + B
  nonneg : 0 ≤ B
  large : 2*(2*B) < S
  falls : ∃ d : Fin (N+1) → ℝ, (∀ j, S ≤ d j) ∧
    ∀ r, 0 < r → ∀ j, |(before961 (fun k => c.line k r) (c.H - c.Q/r) j -
      c.line j r) - (d j - d j*l j/r)| ≤ B

theorem retained1166 (h : Margins1166 c p l S B) (k : Fin N) (hr : 0 < r)
    (ho : ¬ ∃ i, S*|r-l i| ≤ 2*B*r)
    (hin : r ∈ Set.Ico (l k.castSucc) (l k.succ)) :
    p.channel c true k r = c.line k.castSucc r := by
  obtain ⟨d,hd,he⟩ := h.falls
  obtain ⟨h₁,h₂⟩ := away1166 h.nonneg ho h.order (fun j => c.line j r)
    d (c.H - c.Q/r) hr hd (he r hr) k hin
  have hm : c.line k.castSucc r ≤ c.lid r := by
    refine le_inf' _ _ (fun j _ => ?_)
    by_cases hj : j = k.castSucc
    · subst j; exact le_rfl
    exact (le_add_of_nonneg_right h.nonneg).trans (h₂ j hj)
  have hc : c.cap r = c.line k.castSucc r :=
    le_antisymm (c.cap_le_line r k.castSucc)
      (le_min (h₁.trans (le_max_right ..)) hm)
  rw [p.channel_eq_cap _ _ _ (fun j hj => ?_),hc]
  rw [hc, Port.line, h.same]
  have hu := h₂ j.castSucc ((Fin.castSucc_injective _).ne hj)
  unfold Sensor.Curve.line at hu ⊢
  linarith only [hu,h.reserve j]

theorem point1166 (h : Margins1166 c p l S B) (j : Fin N) (hr : 0 < r) :
    |band1166 l j (c.level j.castSucc) r - kept1166 c p l j r| ≤
      2 * stripSum958 S (2*B) l r := by
  have hn : 0 ≤ stripSum958 S (2*B) l r :=
    sum_nonneg fun _ _ => nonneg953 (mul_nonneg (by norm_num) h.nonneg) ..
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left ..))]
  unfold kept1166 band1166
  by_cases hin : r ∈ Set.Ico (l j.castSucc) (l j.succ)
  · rw [rise_of_mem _ _ hin, rise_of_mem _ _ hin, max_eq_right (h.cv.level _),
      max_eq_right (h.pv.level _)]
    rw [sub_le_comm]
    refine le_min (by linarith only [hn]) ?_
    by_cases ho : ∃ i, S*|r-l i| ≤ 2*B*r
    · exact le_trans (by linarith only [h.reserve j,strip1166 h.nonneg ho,hn]) (le_max_left ..)
    rw [retained1166 h j hr ho hin,h.same,Sensor.Curve.line,add_sub_cancel_right]
    exact (sub_le_self _ (by positivity)).trans ((le_max_right ..).trans (le_max_right ..))
  rw [rise_of_notMem _ _ hin,rise_of_notMem _ _ hin,min_eq_left (le_max_left ..),sub_self]
  positivity

open MeasureTheory

def rate1166 (N : ℕ) (B : ℝ) := 2 * ((N+1:ℕ):ℝ) * (4*(2*B)^2)

theorem bill1166 (M : ScaledModel v κ) [WindowLaws M] (I : Sector)
    (h : Margins1166 c p l S B) (j : Fin N) :
    (M.view (Cut.full I) .id 0 (band1166 l j (c.level j.castSucc))).defect
      (M.view (Cut.full I) .id 0 (kept1166 c p l j)) ≤
      Asymptotic.const M.U (I.mass * (rate1166 N B / S)) := by
  have hf := (isBand_Ico (h.pos j.castSucc) (l j.succ)).window_rise 0 (c.level j.castSucc)
  have hg := window1166 h.cv h.pv h.pos j
  obtain ⟨he,he'⟩ := mass959 l h.pos (mul_nonneg (by norm_num) h.nonneg) h.large
  refine (slot_defect M (Cut.full I) hf hg).trans
    (const_le.mpr (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg))
  have hi : Integrable (fun r => band1166 l j (c.level j.castSucc) r -
      kept1166 c p l j r) logHaar := by
    simpa only [sub_zero,band1166] using hf.logIntegrable.sub' hg.logIntegrable
  refine (integral_mono_ae hi.abs he
    (logHaar_ae_pos.mono (fun _ hr => point1166 h j hr))).trans ?_
  rw [← mul_div_assoc] at he'
  exact he'

end
section
open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
set_option maxHeartbeats 6500000
set_option maxRecDepth 42000
variable {N : ℕ} {S B r : ℝ}
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
    {κ : ℝ} {M : ScaledModel v κ} [WindowLaws M] {I : Sector}
    {c : Sensor.Curve N} {p : Sensor.Port N} {l : Fin (N+1) → ℝ}
open WindowPrice.Mux.Schedule.Run

def tilt1166 (d : Fin (N+1) → ℝ) (i : Fin (N+1)) := (∑ k ∈ Iic i, d k) - d 0

theorem zero1166 (d : Fin (N+1) → ℝ) : tilt1166 d 0 = 0 := by
  have h : Iic (0 : Fin (N+1)) = {0} := by ext i; simp
  rw [tilt1166,h,sum_singleton,sub_self]

theorem succ1166 (d : Fin (N+1) → ℝ) (i : Fin N) :
    tilt1166 d i.succ = tilt1166 d i.castSucc + d i.succ := by
  have he : Iic i.succ = insert i.succ (Iic i.castSucc) := by
    ext k
    simp only [mem_Iic,mem_insert,Fin.le_def,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
    omega
  have hn : i.succ ∉ Iic i.castSucc := by rw [mem_Iic,Fin.le_def,Fin.val_succ,Fin.val_castSucc]; omega
  rw [tilt1166,tilt1166,he,sum_insert hn]
  ring

def graph1166 (l h : Fin (N+1) → ℝ) (θ S H : ℝ) : Sensor.Curve N :=
  let d := fun k => drop967 θ S H k * l k
  ⟨H,d 0,h,tilt1166 d⟩

def input1166 (c : Sensor.Curve N) (θ S α : ℝ) : Sensor.Port N :=
  ⟨fun j => clock967 θ S j.castSucc - α,fun j => c.slope j.castSucc⟩

theorem falls1166 {θ H α : ℝ} {h : Fin (N+1) → ℝ}
    (ha : 0 ≤ α) (hh : ∀ j, |h j - clock967 θ S j| ≤ α)
    (l : Fin (N+1) → ℝ) (r : ℝ) (j : Fin (N+1)) :
    let c := graph1166 l h θ S H
    |(before961 (fun k => c.line k r) (c.H - c.Q/r) j - c.line j r) -
      (drop967 θ S H j - drop967 θ S H j*l j/r)| ≤ 2*α := by
  intro z
  have e : before961 (fun k => z.line k r) (z.H - z.Q/r) j - z.line j r =
      before961 h H j - h j - (drop967 θ S H j*l j)/r := by
    cases j using Fin.cases with
    | zero =>
      simp only [before961,Fin.cases_zero,z,graph1166,Sensor.Curve.line,zero1166]
      ring
    | succ i =>
      simp only [before961,Fin.cases_succ,z,graph1166,Sensor.Curve.line,succ1166]
      ring
  rw [e,sub_sub_sub_cancel_right,drop967]
  have hp : |before961 h H j - before961 (clock967 θ S) H j| ≤ α := by
    cases j using Fin.cases with
    | zero => simpa only [before961,Fin.cases_zero,sub_self,abs_zero] using ha
    | succ i => exact hh i.castSucc
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hp,abs_le.mp (hh j)]

theorem concrete1166 {θ H α : ℝ} {h : Fin (N+1) → ℝ}
    (hl : StrictMono l) (hp : ∀ j, 0 < l j)
    (ha : 0 ≤ α) (hs : 2*(2*(2*α)) < S) (ht : (N:ℝ)*S + α ≤ θ)
    (hH : θ+S ≤ H) (hh : ∀ j, |h j - clock967 θ S j| ≤ α) :
    let c := graph1166 l h θ S H
    Margins1166 c (input1166 c θ S α) l S (2*α) := by
  intro z
  have hs' : 0 < S := by linarith only [ha,hs]
  have hd := (margins967 ha hs'.le ht hH).2
  have hpos (j) : 0 < drop967 θ S H j * l j := mul_pos (hs'.trans_le (hd j)) (hp j)
  have ht' (j : Fin (N+1)) : 0 ≤ clock967 θ S j - α := by
    have hj : (j.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    unfold clock967
    linarith only [ht,mul_le_mul_of_nonneg_right hj hs'.le]
  have hu (j) : 0 ≤ z.slope j := by
    change 0 ≤ tilt1166 (fun i => drop967 θ S H i*l i) j
    induction j using Fin.induction with
    | zero => rw [zero1166]
    | succ i ih =>
      rw [succ1166]
      exact add_nonneg ih (hpos _).le
  refine ⟨⟨hpos 0,?_,hu⟩,⟨fun _ => ht' _,fun _ => hu _⟩,hp,hl,fun _ => rfl,?_,
    by positivity,hs,⟨drop967 θ S H,hd,fun r _ j => falls1166 ha hh l r j⟩⟩
  · intro j
    change 0 ≤ h j
    linarith only [ht' j,(abs_le.mp (hh j)).1]
  · intro j
    change h j.castSucc ≤ clock967 θ S j.castSucc - α + 2*α
    linarith only [(abs_le.mp (hh j.castSucc)).2]

end


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.step1166
#print axioms Erdos366.Skeleton.Neutral.away1166
#print axioms Erdos366.Skeleton.Neutral.strip1166
#print axioms Erdos366.Skeleton.Neutral.Margins1166
#print axioms Erdos366.Skeleton.Neutral.retained1166
#print axioms Erdos366.Skeleton.Neutral.point1166
#print axioms Erdos366.Skeleton.Neutral.rate1166
#print axioms Erdos366.Skeleton.Neutral.bill1166
#print axioms Erdos366.Skeleton.Neutral.tilt1166
#print axioms Erdos366.Skeleton.Neutral.zero1166
#print axioms Erdos366.Skeleton.Neutral.succ1166
#print axioms Erdos366.Skeleton.Neutral.graph1166
#print axioms Erdos366.Skeleton.Neutral.input1166
#print axioms Erdos366.Skeleton.Neutral.falls1166
#print axioms Erdos366.Skeleton.Neutral.concrete1166
