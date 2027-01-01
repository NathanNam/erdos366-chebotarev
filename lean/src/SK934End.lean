import SK728End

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


open Real Profile Asymptotic
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
    {κ : ℝ} (L : ScaledModel v κ) {d : ℝ}
set_option maxHeartbeats 5400000
set_option maxRecDepth 30000

theorem factor934 (hd : 0 < d) (m : L.I) (x : L.B)
    (hx : (L.lab m).av x ≤ exp (-(d/L.b m))) :
    ∃ a b : L.B, (L.lab m).av a = exp (-(d/L.b m)) ∧
      a ∈ (L.lab m).O ∧ a ≠ 0 ∧ b ∈ (L.lab m).O ∧ a*b = x := by
  have he : exp (-(d/L.b m)) < 1 := exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr (div_pos hd (L.b_pos m)))
  rcases hx.eq_or_lt with h|h
  · exact ⟨x,1,h,(L.lab m).mem_O_of_lt (h.trans_lt he),
      fun e => by rw [e,map_zero] at h; exact (exp_pos _).ne h,one_mem _,mul_one x⟩
  let a := (L.lab m).lab.scl (d/L.b m)
  have ha : (L.lab m).av a = exp (-(d/L.b m)) := (L.lab m).lab.av_scl _
  have hn : a ≠ 0 := (L.lab m).lab.scl_ne_zero _
  refine ⟨a,x/a,ha,(L.lab m).mem_O_of_lt (ha.trans_lt he),hn,?_,mul_div_cancel₀ x hn⟩
  apply (L.lab m).mem_O_of_lt
  rw [map_div₀,ha,div_lt_one (exp_pos _)]
  exact h

theorem lift934 (hd : 0 < d) (x : L.I → L.B)
    (hx : ∀ᶠ m in L.u, (L.lab m).av (x m) ≤ exp (-(d/L.b m))) :
    ∃ a b : ∀ j, L.R j, L.Val a d ∧ ∀ᶠ j in L.U, a j * b j = L.red j (x j.1) := by
  let y (m : L.I) := if (L.lab m).av (x m) ≤ exp (-(d/L.b m)) then x m else 0
  have hy (m) : (L.lab m).av (y m) ≤ exp (-(d/L.b m)) := by
    unfold y
    split
    · assumption
    rw [map_zero]
    exact (exp_pos _).le
  choose a b ha ha₀ ha' hb he using fun m => factor934 L hd m (y m) (hy m)
  refine ⟨fun j => L.red j (a j.1),fun j => L.red j (b j.1),?_,?_⟩
  · refine ⟨a,.of_forall fun m => ⟨ha₀ m,ha' m⟩,.of_forall fun _ => rfl,?_⟩
    refine tendsto_const_nhds.congr (fun m => ?_)
    rw [ha,Real.log_exp,neg_neg,mul_div_cancel₀ _ (L.b_pos m).ne']
  rw [L.eventually_iff]
  filter_upwards [hx] with m hm
  filter_upwards [(L.lab m).eventually_mem_S (ha₀ m),(L.lab m).eventually_mem_S (hb m)] with j hj hk
  have hp : a m * b m = x m := (he m).trans (ite_eq_left hm)
  exact ((L.lab m).red_mul hj hk).symm.trans (congrArg (L.red ⟨m,j⟩) hp)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.factor934
#print axioms Erdos366.Skeleton.Neutral.lift934
