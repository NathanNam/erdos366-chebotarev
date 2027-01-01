import BreakArchKernel

/-! Identity of the existing one-label formula with the three endpoint
functionals, and consequently independence of the mesh. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

namespace Ends

private theorem split (h : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ l ∈ range N, ∑ m ∈ range N, h l m) =
    (∑ m ∈ range N, h m m) + ∑ l ∈ range N, ∑ m ∈ range l, (h l m + h m l) := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, sum_add_distrib]
    simp only [sum_add_distrib] at ih
    rw [ih]
    ring

theorem label_eq (D : Mesh) (p q : ℝ → ℝ) :
    labelGrid D.N D.z (p ∘ D.z) (q ∘ D.z) =
      eval D (fun t => p t ^ 2) diagFn + square D p p forward - square D p q reflected := by
  have hd : (∑ m ∈ range D.N, gridDiag D.z (p ∘ D.z) m) =
      eval D (fun t => p t ^ 2) diagFn + ∑ m ∈ range D.N, block D.z p p forward m m := by
    unfold eval
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ hm => diag_block p (mem_range.mp hm)
  rw [labelGrid,hd,square_sum,square_sum,split (block D.z p p forward),← add_assoc]
  apply congrArg₂ (· - ·)
  · refine congrArg₂ (· + ·) rfl ?_
    refine sum_congr rfl fun _ hl => sum_congr rfl fun _ hm => ?_
    rw [upper_block p (mem_range.mp hm) (mem_range.mp hl), add_zero]
    exact cross_block p (mem_range.mp hm) (mem_range.mp hl)
  · exact sum_congr rfl fun _ hl => sum_congr rfl fun _ hm =>
      reflect_block p q (mem_range.mp hl) (mem_range.mp hm)

variable {D E : Mesh} {p q : ℝ → ℝ}

theorem On.sq (hp : On D p) : On D (fun t => p t ^ 2) := by
  constructor
  · exact fun m hm u hu => congrArg (· ^ 2) (hp.1 m hm u hu)
  · intro u hu h
    simp only [hp.2 u hu h]
    norm_num

theorem on_zero (D : Mesh) : On D (fun _ => 0) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem label_invariant (hd : On D p) (he : On E p) (hd' : On D q) (he' : On E q) :
    labelGrid D.N D.z (p ∘ D.z) (q ∘ D.z) =
      labelGrid E.N E.z (p ∘ E.z) (q ∘ E.z) := by
  rw [label_eq,label_eq,invariant hd.sq he.sq,square_invariant hd he hd he,
    square_invariant hd he hd' he']

end Ends

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail

#print axioms Ends.label_eq
#print axioms Ends.label_invariant
