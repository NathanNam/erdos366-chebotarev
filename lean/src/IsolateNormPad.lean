import IsolateNormClusters
import IsolateJoinPad
import IsolateHSRows

namespace Global366.SlotEnergy.Component.Splice.Cross.Masked
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
variable {K : Type} [Field K] [NumberField K] {x y c d : K}
open Net

open Tail.Sink.LiftChain Join

variable {I W Q R : Type}

theorem row_pad [Fintype I] [Fintype W] (e : Coord n I ↪ Coord n W)
    (he : ∀ i, e (.inl i) = .inl i) (x : Coord n I → ℂ) :
    row (pad e x) = row x := by
  have hleft (i : Fin (n+1)) : pad e x (.inl i) = x (.inl i) := by
    simpa only [he] using on_image e x (.inl i)
  let fee := fun j => ‖Inputs.idealRow (pad e x) j‖^2 / coordWeight j
  have sub : (univ : Finset (Coord n I)).map e ⊆ univ := subset_univ _
  have h0 : ∀ j ∈ univ, j ∉ (univ : Finset (Coord n I)).map e → fee j = 0 := by
    rintro (j|j) _ hj
    · exact False.elim (hj (mem_map.mpr ⟨.inl j,mem_univ _,he j⟩))
    · have h : Sum.inr j ∉ Set.range e := fun ⟨i,hi⟩ => hj (mem_map.mpr ⟨i,mem_univ _,hi⟩)
      simp [fee,Inputs.idealRow,off_image e x _ h]
  change (∑ j, fee j) = _
  rw [← sum_subset sub h0,sum_map,Tail.Sink.LiftChain.row]
  refine sum_congr rfl ?_
  rintro (i|i) _
  · simp only [fee,he,Inputs.idealRow,Sum.elim_inl,hleft,coordWeight]
  · cases hj : e (.inr i) with
    | inl j => exact False.elim (Sum.inr_ne_inl (e.injective (hj.trans (he j).symm)))
    | inr j =>
      have h : pad e x (.inr j) = x (.inr i) := by rw [← hj,on_image]
      simp only [fee,Inputs.idealRow,Sum.elim_inr,h,coordWeight]

theorem pad_limit {Y : I → ℂ} {F : ℕ → I → K} (e : I ↪ W) (τ : K →ₐ[ℚ] ℂ)
    (h : ∀ i, Tendsto (fun l => τ (F l i)) atTop (𝓝 (Y i))) (j : W) :
    Tendsto (fun l => τ (pad e (F l) j)) atTop (𝓝 (pad e Y j)) := by
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    simpa only [on_image] using h i
  · simp only [off_image e _ _ hj,map_zero]
    exact tendsto_const_nhds

/-- Arbitrary zero extensions fixing the symmetric columns preserve
the exact squared norm when the incoming rows are reindexed. -/
theorem hs_pad [Fintype R] [Fintype Q] [Fintype W] {S : Q → Type} [∀ q, Fintype (S q)]
    (e : ∀ q, Coord n (S q) ↪ Coord n W) (he : ∀ q i, e q (.inl i) = .inl i)
    (a : R ≃ (Σ q, Coord n (S q)))
    (Y : ∀ q, (K →ₐ[ℚ] ℂ) → Coord n (S q) → Coord n (S q) → ℂ)
    (τ : K →ₐ[ℚ] ℂ) :
    Inputs.idealHS2 (fun ρ i => pad (e (a i).1) (Y (a i).1 ρ (a i).2)) τ =
      ∑ q, Inputs.idealHS2 (Y q) τ := by
  let fee := fun i : Σ q, Coord n (S q) => row (pad (e i.1) (Y i.1 τ i.2))
  change (∑ i, fee (a i)) = _
  rw [Equiv.sum_comp a fee,Fintype.sum_sigma]
  exact sum_congr rfl (fun q _ => sum_congr rfl (fun i _ => row_pad (e q) (he q) _))

end
end Global366.SlotEnergy.Component.Splice.Cross.Masked
open Global366.SlotEnergy.Component.Splice.Cross.Masked
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Masked.row_pad
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Masked.pad_limit
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Masked.hs_pad
