import SK1159Both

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


open Gauss Degree PowerPrice Finset Asymptotic Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 71000

variable {E K : Type} [Field E] [NumberField E] [Field K] [CharZero K] [IsAlgClosed K]
    {e : E →+* K} {P : Gauss.System e} (Z : Zoom P) (v : FinPlace E) (hv : P.Valid)

include hv in
theorem transfer1159 {ν X : ℕ → Type} [∀ n, Finite (ν n)] [∀ n, Finite (X n)]
    [∀ n, Nonempty (X n)] (T : ∀ n, 0 < n → Trial K (ν n) (X n)) (w : ∀ n, ν n → ℝ) :
    Asymptotic.mk Z.U (fun j => P.coldPrice (T (Z.b j) (Z.b_pos j)) (w (Z.b j))) =
    Asymptotic.mk Z.U (fun j => (T (Z.b j) (Z.b_pos j)).price P.arena
      ((Z.coldLab v).lab j).toPriceAt (w (Z.b j))) := by
  let f : ℕ → ∀ r, P.Ω v r → ℝ := fun n _ p =>
    if h : 0 < n then P.loss (T n h) (w n) p else 0
  have h : Tendsto (fun j => f (Z.b j) (Z.t j) (Z.cold v j)) Z.U (𝓝 0) := by
    refine Z.calm_cold f ?_ ?_ ?_
    · intro n hn r hr
      simp only [f,dite_eq_left hn]
      exact hv.bdd _ _ _ hr
    · intro n hn r hr
      simp only [f,dite_eq_left hn]
      exact hv.nonneg _ _ hr
    · intro n hn
      simp only [f,dite_eq_left hn]
      exact hv.mean_tendsto _ _ (fun _ => w n) tendsto_id
  apply Asymptotic.mk_eq.mpr
  apply h.congr'
  filter_upwards with j
  simp only [f,dite_eq_left (Z.b_pos j)]
  rfl

theorem scale1159 {Ω : Type} (U : Ultrafilter Ω) (A B : Ω → ℝ) (H : ℝ)
    {κ ε : ℝ} (hk : 0 < κ) (he : 0 < ε)
    (h : Asymptotic.mk U A - Asymptotic.mk U B ≤ const U (ε*H)) :
    Asymptotic.mk U (fun j => κ/ε * (A j - B j)) ≤ const U (κ*H) := by
  rw [Asymptotic.mk_const_mul,Asymptotic.mk_sub]
  refine (smul_le_smul_of_nonneg_left h (div_pos hk he).le).trans ?_
  rw [← Asymptotic.const_mul,← mul_assoc,div_mul_cancel₀ _ he.ne']

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.transfer1159
#print axioms Erdos366.Skeleton.Neutral.scale1159
