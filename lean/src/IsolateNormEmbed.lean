import IsolateNormPad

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
variable {W Q R : Type} {S : Q → Type}
  (e : ∀ q, Coord n (S q) ↪ Coord n W)
  (a : (Σ q, Coord n (S q)) ↪ R)

def assemble {L : Type} [Field L] (Y : ∀ q, Coord n (S q) → Coord n (S q) → L)
    (i : R) (j : Coord n W) : L :=
  pad a (fun w => pad (e w.1) (Y w.1 w.2) j) i

theorem assemble_in {L : Type} [Field L] (Y : ∀ q, Coord n (S q) → Coord n (S q) → L)
    (w : Σ q, Coord n (S q)) :
    assemble e a Y (a w) = pad (e w.1) (Y w.1 w.2) := by
  funext j
  exact on_image a _ _

theorem assemble_out {L : Type} [Field L] (Y : ∀ q, Coord n (S q) → Coord n (S q) → L)
    (i : R) (hi : i ∉ Set.range a) : assemble e a Y i = 0 := by
  funext j
  exact off_image a _ _ hi

theorem assemble_limit (τ : K →ₐ[ℚ] ℂ)
    {F : ℕ → ∀ q, Coord n (S q) → Coord n (S q) → K}
    {Y : ∀ q, Coord n (S q) → Coord n (S q) → ℂ}
    (h : ∀ q i j, Tendsto (fun l => τ (F l q i j)) atTop (𝓝 (Y q i j))) (i : R)
    (j : Coord n W) :
    Tendsto (fun l => τ (assemble e a (F l) i j)) atTop (𝓝 (assemble e a Y i j)) :=
  pad_limit a τ (fun w => pad_limit (e w.1) τ (h w.1 w.2) j) i

theorem assemble_hs [Fintype R] [Fintype Q] [Fintype W] [∀ q, Fintype (S q)]
    (he : ∀ q i, e q (.inl i) = .inl i)
    (Y : ∀ q, (K →ₐ[ℚ] ℂ) → Coord n (S q) → Coord n (S q) → ℂ)
    (τ : K →ₐ[ℚ] ℂ) :
    Inputs.idealHS2 (fun ρ => assemble e a (fun q => Y q ρ)) τ =
      ∑ q, Inputs.idealHS2 (Y q) τ := by
  let fee := fun i => row (assemble e a (fun q => Y q τ) i)
  have sub : univ.map a ⊆ univ := subset_univ _
  have h0 : ∀ i ∈ univ, i ∉ univ.map a → fee i = 0 := by
    intro i _ hi
    have h : i ∉ Set.range a := fun ⟨v,hv⟩ => hi (mem_map.mpr ⟨v,mem_univ _,hv⟩)
    simp [fee,assemble_out _ _ _ _ h,Tail.Sink.LiftChain.row,Inputs.idealRow]
  change (∑ i, fee i) = _
  rw [← sum_subset sub h0,sum_map,Fintype.sum_sigma]
  refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => ?_
  unfold fee
  rw [assemble_in]
  exact row_pad (e q) (he q) _

end
end Global366.SlotEnergy.Component.Splice.Cross.Masked
open Global366.SlotEnergy.Component.Splice.Cross.Masked
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Masked.assemble_in
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Masked.assemble_out
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Masked.assemble_limit
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Masked.assemble_hs
