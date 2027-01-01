import LevelArchF

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Arch
open GainLink.Packet GainLink NumberField Finset Interlace
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000

variable {K : Type} [Field K] [NumberField K] {M n j r : ℕ}
  {T : Slots K M} {I J : Type} [Fintype I] [Fintype J]
  (W : Batch T I J (copies r))

def form (g d : Aut K) : Form :=
  (∑ i, outer (gridValues grid.z (W.delivered i) g) (gridValues grid.z (W.delivered i) d)) -
    ∑ i, outer (gridValues grid.z (W.displaced i) g) (gridValues grid.z (W.displaced i) d)

theorem form_apply (g d : Aut K) (l m : ℕ) :
    form W g d l m =
      (∑ i, (W.delivered i g (grid.z l):ℝ) * W.delivered i d (grid.z m)) -
      (∑ i, (W.displaced i g (grid.z l):ℝ) * W.displaced i d (grid.z m)) := by
  simp only [form,Pi.sub_apply,Finset.sum_apply,outer,gridValues]

variable [IsGalois ℚ K]

theorem embedding (φ : K →+* ℂ) :
    (∑ i, archEmbedding grid.N grid.z (W.delivered i) φ) -
    (∑ i, archEmbedding grid.N grid.z (W.displaced i) φ) =
      ∑ g, kernel (form W g g) (form W g (partner φ g)) := by
  unfold archEmbedding
  rw [sum_comm (s:=univ (α:=I)),sum_comm (s:=univ (α:=J)),← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  have hg : partner φ g ≠ g := fun h => T.distinct φ g (congrArg T.label h)
  simp only [form,sub,kernel_sum,ordinary,ite_eq_right hg]

theorem average :
    (∑ i, grid.A (W.delivered i)) - (∑ i, grid.A (W.displaced i)) =
    (∑ φ : K →+* ℂ, ∑ g, kernel (form W g g) (form W g (partner φ g))) /
      (Module.finrank ℚ K:ℝ) := by
  unfold Mesh.A archGrid
  rw [← sum_div,← sum_div,← sub_div,sum_comm (s:=univ (α:=I)),
      sum_comm (s:=univ (α:=J)),← sum_sub_distrib]
  exact congrArg (· / (Module.finrank ℚ K:ℝ)) (sum_congr rfl fun φ _ => embedding W φ)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Arch
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Arch
#print axioms form_apply
#print axioms embedding
#print axioms average
