import SK963End
import SK960End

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


open Real Sensor Profile Finset Asymptotic
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) (I : Sector) [Bose]
variable {D : Type} [Fintype D] {N : ℕ}
variable (l δ : Fin (N+1) → D → ℝ) (h : Fin N → D → ℝ)
  (a T : Fin (N+1) → ℝ) {R r₀ H r B S : ℝ}
set_option maxHeartbeats 7200000
set_option maxRecDepth 36000


theorem column964
    (hr : 0 < R) (h₀ : 0 < r₀) (hh : 0 ≤ H)
    (ha : ∀ j, 0 ≤ a j) (hm : ∀ k i, h k i ≤ a k.castSucc + B)
    (hB : R * Fintype.card D / r₀ ≤ B)
    (hc : ∀ k, |before961 a H k - a k - T k| ≤ B)
    (hs : ∀ k i, |δ k i| ≤ B*r₀)
    (hR : R ≤ B*r₀) (hS : 2*(4*B) < S) (hT : ∀ k, S ≤ T k)
    (hstep : ∀ k : Fin N, T k.succ = S)
    (horder : ∀ i, StrictMono fun k => l k i)
    (hl : ∀ k i, r₀ ≤ l k i) (hw : ∀ k i, 0 ≤ coeff962 l δ T k i) (i : D) :
    fee945 L (Cut.full I) (fun k => lower949 l (coeff962 l δ T) h a R r₀ k i)
      (fun k => target949 l a R r₀ H k i) (fun k => coeff962 l δ T k i) -
      toll L I (baseline952 H (fun k => height961 h a k i) (fun k => T k*l k i)) ≤
      Asymptotic.const L.U (I.mass * ((2:ℝ) * ((N+1:ℕ):ℝ) * (4*(4*B)^2/S) -
        ∑ k, δ k i/l k i)) := by
  have hb : 0 ≤ B := le_trans (by positivity) hB
  have hp : 0 < S := lt_of_le_of_lt (by positivity) hS
  have hc' : 0 ≤ 4*B := by positivity
  obtain ⟨hq,ht,_⟩ := profiles949 l (coeff962 l δ T) h a R r₀ H hr h₀ ha hl
  refine compare960 L I H (fun k => l k i) (fun k => height961 h a k i)
    (fun k => T k*l k i) (fun k => δ k i) (fun k => target949 l a R r₀ H k i)
    (fun k => lower949 l (coeff962 l δ T) h a R r₀ k i)
    (fun k => h₀.trans_le (hl k i))
    (fun k => mul_pos (hp.trans_le (hT k)) (h₀.trans_le (hl k i)))
    (fun k => hw k i) (fun k => ht k i) (fun k => hq k i) hc' hS ?_
  intro r hpos
  by_cases e : r₀ ≤ r
  · exact active963 l δ h a T hr h₀ e hh ha hm hB hc hs hR hp.le hT hstep horder i
  have hzero (k) : target949 l a R r₀ H k i r = 0 := by
    unfold target949
    cases k using Fin.cases with
    | zero => rw [Fin.cases_zero,rise,ite_eq_right (show r ∉ Set.Ici r₀ from e)]
    | succ k => rw [Fin.cases_succ,low936,ite_eq_right e]
  have hv (k) : max 0 (target949 l a R r₀ H k i r -
      lower949 l (coeff962 l δ T) h a R r₀ k i r - (T k*l k i+δ k i)/r) = 0 := by
    rw [hzero]
    exact max_eq_left ((sub_le_self _ (div_nonneg (hw k i) hpos.le)).trans
      (sub_le_self _ ((hq k i).le hpos)))
  have hf (k) : ¬ l k i < r := not_lt.mpr ((lt_of_not_ge e).le.trans (hl k i))
  simp only [hv,correction952,ite_eq_right (hf _),sum_const_zero,add_zero]
  exact (sub_nonpos.mpr (le_max_left ..)).trans (mul_nonneg (by norm_num)
    (sum_nonneg fun _ _ => nonneg953 hc' ..))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.column964
