import SK798End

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


open Finset Real Erdos366.Register Erdos366.A6
set_option maxHeartbeats 4100000
set_option maxRecDepth 24000
variable {h : ℕ} (s : Spacing.Data (h+1)) (d : Fin h → ℝ) (hd : ∀ i, 0 < d i)
include hd

theorem last799 : (spaced790 s d hd).F (Fin.last h) ≤ s.r := by
  let e : Fin h → ℝ := fun _ => 0
  have hp : ∀ i, 0 ≤ e i := fun _ => le_rfl
  have he := compress794 s d e hd (fun i => (hd i).le) hp (Fin.last h)
    (fun j hij => False.elim ((Fin.le_last j).not_gt hij))
  have ht (j : Fin h) : component795 s e (Fin.last h) j = 1 := by
    have hj := Fin.castSucc_lt_last j
    have hh := (origin793 s e hp).1 hj
    rw [before795 s e _ j hj,show e j = 0 from rfl, add_zero,div_self (sub_pos.mpr hh).ne']
  have hz : z789 s e (Fin.last h) = s.r := by rw [(ends789 s e).2];simp [e]
  rw [telescope795,hz] at he
  simpa only [ht,prod_const_one,second795,lt_self_iff_false,ite_false,mul_one] using he

theorem cap799 : (spaced790 s d hd).cap ≤
    s.r + ((s.r + ∑ j, d j)^2 / 2) * (∑ i, exp (1 - pressure775 (x789 s) d i) / d i) := by
  have hh (i : Fin h) : (univ.filter (i.castSucc < ·)).Nonempty :=
    ⟨Fin.last h,mem_filter.mpr ⟨mem_univ _,Fin.castSucc_lt_last _⟩⟩
  have he : ¬ (univ.filter (Fin.last h < ·)).Nonempty := by
    rintro ⟨j,hj⟩
    exact (Fin.le_last j).not_gt (mem_filter.mp hj).2
  rw [Bands.cap,Fin.sum_univ_castSucc,ite_eq_right he,add_comm]
  refine add_le_add (last799 s d hd) ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [ite_eq_left (hh i)]
  linarith only [interior798 s d hd i]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.last799
#print axioms Erdos366.Skeleton.Neutral.cap799
