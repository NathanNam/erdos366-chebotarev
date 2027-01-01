import SK1197End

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


open Real Finset Profile
set_option maxHeartbeats 12300000
set_option maxRecDepth 54000

def clipped1198 (H S h a l u α β c r : ℝ) :=
  max 0 (min (min (H-(H*l+α)/r) (-S+(S*u+β)/r)) (h+c/r) - a)

theorem before1198 {l r D a d C : ℝ} (hl : 0 < l) (hr : 0 < r) (he : 2*r < l)
    (hd : 2*C ≤ D) (hc : |a| + 2*|d|/l ≤ C) :
    D - (D*l+d)/r ≤ a := by
  have hh₀ := (le_add_of_nonneg_right (by positivity : 0 ≤ 2*|d|/l)).trans hc
  have hh := (abs_nonneg a).trans hh₀
  have hm := (div_le_iff₀ hl).mp (show 2 * |d|/l ≤ C-|a| by linarith)
  have hD : C ≤ D := by linarith
  have hp : 0 ≤ D - a := by linarith [le_abs_self a]
  rw [sub_le_comm,le_div_iff₀ hr]
  nlinarith only [hm,neg_le_abs d, mul_le_mul_of_nonneg_right hD hl.le,
    mul_le_mul_of_nonneg_left he.le hp,mul_le_mul_of_nonneg_right (neg_le_abs a) hl.le]

theorem off1198 {S C l r D : ℝ} (hr : 0 < r) (hc : 0 ≤ C) (hd : S ≤ D)
    (he : ¬ S * |r-l| ≤ 2*C*r) :
    (r < l ∧ D - D*l/r ≤ -(2*C)) ∨ (l < r ∧ 2*C ≤ D - D*l/r) := by
  have h := (not_le.mp he).trans_le (mul_le_mul_of_nonneg_right hd (abs_nonneg (r-l)))
  rcases le_total r l with hx|hx
  · rw [abs_of_nonpos (sub_nonpos.mpr hx)] at h
    have hne : r ≠ l := by
      intro hrl
      rw [← hrl,sub_self,neg_zero,mul_zero] at h
      exact (not_lt_of_ge (by positivity : 0 ≤ 2*C*r)) h
    refine Or.inl ⟨lt_of_le_of_ne hx hne,?_⟩
    rw [sub_le_comm,le_div_iff₀ hr]
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hx)] at h
  have hne : l ≠ r := by
    intro hlr
    rw [hlr,sub_self,mul_zero] at h
    exact (not_lt_of_ge (by positivity : 0 ≤ 2*C*r)) h
  refine Or.inr ⟨lt_of_le_of_ne hx hne,?_⟩
  rw [le_sub_comm,div_le_iff₀ hr]
  linarith

theorem size1198 {l r a d C : ℝ} (hl : 0 < l) (hr : 0 < r) (he : l ≤ 2*r)
    (hc : |a| + 2*|d|/l ≤ C) :
    |a + d/r| ≤ C := by
  have hd' : |d| / r ≤ 2*|d|/l := by
    rw [div_le_div_iff₀ hr hl]
    nlinarith [mul_le_mul_of_nonneg_left he (abs_nonneg d)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos hr]
  exact (add_le_add_right hd' _).trans hc

theorem clip1198 (B : Band) (H S h a α β c C : ℝ)
    (ha : |a| + 2*|α|/B.lo ≤ C) (hb : |a| + 2*|β|/B.lo ≤ C)
    (ht : |h-a| + 2*|c|/B.lo ≤ C) (hs : 2*C < S) (hd : S ≤ H) (r : ℝ) (hr : 0 < r) :
    |clipped1198 H S h a B.lo B.hi α β c r - B.lid 0 (h-a) c r| ≤
      strip953 S (2*C) B.lo r + strip953 S (2*C) B.hi r := by
  have hl := B.pos
  have hc : 0 ≤ C := (show 0 ≤ |a| + 2*|α|/B.lo by positivity).trans ha
  have hp : 0 ≤ 2*C := by positivity
  have hn := nonneg953 hp S B.lo r
  have hn' := nonneg953 hp S B.hi r
  have hlow (e : H-(H*B.lo+α)/r ≤ a) :
      clipped1198 H S h a B.lo B.hi α β c r = 0 := by
    unfold clipped1198
    exact max_eq_left (sub_nonpos.mpr ((min_le_left ..).trans ((min_le_left ..).trans e)))
  have hhigh (e : -S+(S*B.hi+β)/r ≤ a) :
      clipped1198 H S h a B.lo B.hi α β c r = 0 := by
    unfold clipped1198
    exact max_eq_left (sub_nonpos.mpr ((min_le_left ..).trans ((min_le_right ..).trans e)))
  by_cases he : B.lo ≤ 2*r
  · have hu := abs_le.mp (size1198 hl hr he ht)
    have hu' : h+c/r-a ≤ C := by linarith only [hu.2]
    have hbound : |clipped1198 H S h a B.lo B.hi α β c r - B.lid 0 (h-a) c r| ≤ C := by
      have h₁ : 0 ≤ B.lid 0 (h-a) c r ∧ B.lid 0 (h-a) c r ≤ C := by
        unfold Band.lid
        split
        · exact ⟨le_max_left .., max_le hc hu.2⟩
        exact ⟨le_rfl,hc⟩
      unfold clipped1198
      refine abs_le.mpr ⟨?_,?_⟩
      · rw [← neg_sub,neg_le_neg_iff]
        exact (sub_le_self _ (le_max_left ..)).trans h₁.2
      exact (sub_le_self _ h₁.1).trans (max_le hc ((sub_le_sub (min_le_right _ _) le_rfl).trans hu'))
    by_cases e : S * |r-B.lo| ≤ 2*C*r
    · apply hbound.trans
      exact (show C ≤ strip953 S (2*C) B.lo r by rw [strip953,ite_eq_left e]; linarith).trans
        (le_add_of_nonneg_right hn')
    by_cases e' : S * |r-B.hi| ≤ 2*C*r
    · apply hbound.trans
      exact (show C ≤ strip953 S (2*C) B.hi r by rw [strip953,ite_eq_left e']; linarith).trans
        (le_add_of_nonneg_left hn)
    have ha' := abs_le.mp (size1198 hl hr he ha)
    have hb' := abs_le.mp (size1198 (a:=-a) (d:=β) (C:=C) hl hr he (by simpa only [abs_neg] using hb))
    suffices eq : clipped1198 H S h a B.lo B.hi α β c r = B.lid 0 (h-a) c r by
      rw [eq,sub_self,abs_zero]
      exact add_nonneg hn hn'
    rcases off1198 hr hc hd e with ⟨hrl,h₁⟩|⟨hrl,h₁⟩
    · rw [hlow (by rw [add_div]; linarith), B.lid_of_notMem _ _ _ (fun m => hrl.not_ge m.1)]
    · rcases off1198 hr hc (le_refl S) e' with ⟨hru,h₂⟩|⟨hru,h₂⟩
      · have eq : h+c/r ≤ min (H-(H*B.lo+α)/r) (-S+(S*B.hi+β)/r) :=
          le_min (by rw [add_div]; linarith) (by rw [add_div]; linarith)
        rw [clipped1198,min_eq_right eq,B.lid_of_mem _ _ _ (show r ∈ B from ⟨hrl.le,hru⟩),
          show h+c/r-a = h-a+c/r by ring]
      · rw [hhigh (by rw [add_div]; linarith), B.lid_of_notMem _ _ _ (fun m => hru.not_ge m.2.le)]
  · have hlt := lt_of_not_ge he
    rw [hlow (before1198 hl hr hlt (hs.le.trans hd) ha),
      B.lid_of_notMem _ _ _ (fun m => hlt.not_ge (by linarith [m.1]))]
    rw [sub_self,abs_zero]
    exact add_nonneg hn hn'


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.clipped1198
#print axioms Erdos366.Skeleton.Neutral.before1198
#print axioms Erdos366.Skeleton.Neutral.off1198
#print axioms Erdos366.Skeleton.Neutral.size1198
#print axioms Erdos366.Skeleton.Neutral.clip1198
