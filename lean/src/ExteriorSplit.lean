import ExteriorKernel

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open GainLink.Packet GainLink NumberField Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {D : Mesh}
  {l m k cap : ℕ} {X : ℝ}



def changeAt (D : Mesh) (g d : Aut K) (a b : Prof K) (l m : ℕ) :=
  pairLoss (a g (D.z l)) (b g (D.z l)) (a d (D.z m)) (b d (D.z m))

def joint (D : Mesh) (g d : Aut K) (a : Prof K) :=
  labelGrid D.N D.z (gridValues D.z a g) (gridValues D.z a d)

theorem joint_split (D : Mesh) (g d : Aut K) (a b : Prof K) :
    joint D g d a + joint D g d b - (joint D g d (lower a b) + joint D g d (upper a b)) =
      (∑ l ∈ range D.N, ∑ m ∈ range l, coeff false D l m * changeAt D g g a b l m) +
      (∑ l ∈ range D.N, ∑ m ∈ range D.N, coeff true D l m * changeAt D g d a b l m) := by
  let diag (q : Prof K) := ∑ m ∈ range D.N, gridDiag D.z (gridValues D.z q g) m
  let direct (q : Prof K) := ∑ l ∈ range D.N, ∑ m ∈ range l, gridCross D.z (gridValues D.z q g) l m
  let ref (q : Prof K) := ∑ l ∈ range D.N, ∑ m ∈ range D.N,
    gridReflect D.z (gridValues D.z q g) (gridValues D.z q d) l m
  have hd : diag a + diag b = diag (lower a b) + diag (upper a b) := by
    simp only [diag,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [gridDiag,gridValues,lower,upper]
    rcases le_total (a g (D.z i)) (b g (D.z i)) with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,add_comm]
  have hc : direct a + direct b - (direct (lower a b) + direct (upper a b)) =
      ∑ l ∈ range D.N, ∑ m ∈ range l, coeff false D l m * changeAt D g g a b l m := by
    simp only [direct,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp [gridCross,gridValues,crossSource,lower,upper,coeff,integrand,changeAt,pairLoss]
    ring
  have hr : ref (lower a b) + ref (upper a b) - (ref a + ref b) =
      ∑ l ∈ range D.N, ∑ m ∈ range D.N, coeff true D l m * changeAt D g d a b l m := by
    simp only [ref,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp [gridReflect,gridValues,reflectionSource,lower,upper,coeff,integrand,changeAt,pairLoss]
    ring
  have he (q : Prof K) : joint D g d q = diag q + direct q - ref q := rfl
  rw [he,he,he,he,←hc,←hr]
  linarith

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
#print axioms joint_split
