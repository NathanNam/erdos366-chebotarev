import SK425End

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


open WindowPrice Sensor Profile Asymptotic
variable {K X J D : Type} [Field K] [NumberField K] {A : Env X}
    {N : ℕ} {P : Mux K A J D N} {v : FinPlace K}
    (L : ScaledModel v 0)
set_option maxHeartbeats 6600000
set_option maxRecDepth 17000

def scl728 (d : ℝ) (m : L.I) : L.B :=
  (L.lab m).lab.scl (d/L.b m)

theorem abs728 (d : ℝ) (m : L.I) :
    (L.lab m).av (scl728 L d m) = Real.exp (-(d / L.b m)) :=
  (L.lab m).lab.av_scl _

theorem nz728 (d : ℝ) (m : L.I) : scl728 L d m ≠ 0 :=
  (L.lab m).lab.scl_ne_zero _

theorem ring728 {d : ℝ} (h : 0 < d) (m : L.I) : scl728 L d m ∈ (L.lab m).O := by
  apply (L.lab m).mem_O_of_lt
  rw [abs728,Real.exp_lt_one_iff,neg_neg_iff_pos]
  exact div_pos h (L.b_pos m)

theorem val728 {d : ℝ} (h : 0 < d) :
    L.Val (fun k => L.red k (scl728 L d k.1)) d := by
  refine ⟨scl728 L d,.of_forall fun m => ⟨ring728 L h m,nz728 L d m⟩,
    .of_forall fun _ => rfl,?_⟩
  refine tendsto_const_nhds.congr (fun m => ?_)
  rw [abs728,Real.log_exp,neg_neg,mul_div_cancel₀ _ (L.b_pos m).ne']

variable {L} {S : P.Schedule v 0} {T : ℝ} (R : S.Run T L)

def rate728 (S : P.Schedule v 0) (T G : ℝ) (i : D) (j : Fin (N+1)) :=
  (S.curve T i (P.core i)).slope j + G/2

theorem positive728 {G : ℝ} (hG : 0 < G) (i : D) (j : Fin (N+1))
    (ok : S.OK T) : 0 < rate728 S T G i j :=
  add_pos_of_nonneg_of_pos ((ok.curve i (P.core i)).slope j) (half_pos hG)

theorem strict728 (i : D) (j : Fin (N+1)) {G : ℝ} (hG : 0 < G)
    (m : L.I) {x : L.B}
    (hx : (L.lab m).av x ≤ Real.exp (-((P.score S.h T 0 S.β i (j,none) + G)/L.b m))) :
    (L.lab m).av (x / R.gauge i m / scl728 L (rate728 S T G i j) m) < 1 := by
  rw [map_div₀,map_div₀,abs728,R.av_gauge,div_lt_iff₀ (Real.exp_pos _),one_mul,
    div_lt_iff₀ (Real.exp_pos _),← Real.exp_add]
  apply hx.trans_lt
  rw [Real.exp_lt_exp,← neg_add,neg_lt_neg_iff,← add_div]
  apply (div_lt_div_iff_of_pos_right (L.b_pos m)).mpr
  simp [rate728,Mux.curve,Mux.Schedule.γ,Mux.score]
  linarith

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scl728
#print axioms Erdos366.Skeleton.Neutral.abs728
#print axioms Erdos366.Skeleton.Neutral.nz728
#print axioms Erdos366.Skeleton.Neutral.ring728
#print axioms Erdos366.Skeleton.Neutral.val728
#print axioms Erdos366.Skeleton.Neutral.rate728
#print axioms Erdos366.Skeleton.Neutral.positive728
#print axioms Erdos366.Skeleton.Neutral.strict728
