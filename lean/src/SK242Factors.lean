import SK242Pivot
import SK242Gamma
import SK212End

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


open Global366.GainLink.Packet
variable {C D Y : Type} [Fintype C] [Fintype D] [Fintype Y]
  (e : C ⊕ D ≃ Y) (r : Fin (Fintype.card C) ⊕ D ≃ Fin (Fintype.card Y))
  (M : Matrix (Fin (Fintype.card C)) C (𝓞 E))
variable {I : Type} [Fintype I]

omit [IsGalois ℚ E] [NumberField E] in
theorem discount242 (hr : StrictMono (fun i => r (.inl i))) (hm : Function.Bijective M.mulVec)
    (mesh : Mesh) (m : ℕ) (q : Y → Profile I) (i : Fin (Fintype.card C)) :
    discount212 mesh m q ((pad232 e M).submatrix r.symm id) (r (.inl i)) =
      discount212 mesh m (fun c => q (e (.inl c))) M i := by
  unfold discount212
  simp only [pivot242 e r M hr hm]

omit [IsGalois ℚ E] in
theorem forecast242 (hr : StrictMono (fun i => r (.inl i))) (hm : Function.Bijective M.mulVec)
    (mesh : Mesh) (m : ℕ) (q : Y → Profile I) (s : Y → ℝ) (b : ℝ)
    (h : Fin (Fintype.card C) → ℝ) :
    let N := (pad232 e M).submatrix r.symm id
    let k := Sum.elim h (fun _ : D => (0:ℝ)) ∘ r.symm
    (∑ i, k i * (b + gamma N s (· < ·) i - discount212 mesh m q N i)) =
      ∑ i, h i * (b + gamma M (fun c => s (e (.inl c))) (· < ·) i -
        discount212 mesh m (fun c => q (e (.inl c))) M i) := by
  intro N k
  rw [← r.sum_comp,Fintype.sum_sum_type]
  simp only [k,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,
    zero_mul,Finset.sum_const_zero,add_zero]
  exact Finset.sum_congr rfl fun i _ => by
    unfold N
    rw [gamma242 e r M hr s i,discount242 e r M hr hm mesh m q i]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.discount242
#print axioms Erdos366.Skeleton.Neutral.forecast242
