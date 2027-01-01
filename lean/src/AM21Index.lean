import AL21Realize

namespace Erdos366.Leading
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.TwoBlocks Erdos366.ManyBlocks
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.GraphLift Erdos366.Cells Erdos366.Bands
open Erdos366.SourceLists Erdos366.HeadBlock Erdos366.Split
open Set MeasureTheory
variable {p : Nat.Primes} {E ι β γ : Type} [Field E] {k m n : ℕ}
variable {A : Family p β} (G : β → Fontaine.Branch p E) (q : β → ℕ)
    (Y : Data p E m) (u : ℝ) (color : ℝ → γ) (C : Table A q γ E m) (r : Allocation A q γ)
    (i : Cell A false γ)

/-- The source occurrences, with no reference to a profile, color or old row label. -/
abbrev Occ (Y : Data p E m) (u : ℝ) := Σ t : Layer.Slot p E, Idx (readList Y u t)
def placeAt (a : Occ Y u) := a.1
def orderAt (a : Occ Y u) := orders (readList Y u a.1) a.2
def blockAt (a : Occ Y u) := labels (readList Y u a.1) a.2
def rowAt (a : Occ Y u) := coeffs (readList Y u a.1) a.2

theorem indexed (h : Represents G q Y color C r) (hu : u ∈ piece color i) :
    ∃ e : Occ Y u ≃ Live q i,
      placeAt Y u = location G q i ∘ e ∧ orderAt Y u = countAt q i ∘ e ∧
      blockAt Y u = r i ∘ e ∧ rowAt Y u = C i ∘ e := by
  choose f hq hc hr using h i u hu
  let e := (Equiv.sigmaCongrRight fun t => (f t).symm).trans
    (Equiv.sigmaFiberEquiv (location G q i))
  refine ⟨e,?_,?_,?_,?_⟩
  · funext z
    obtain ⟨t,a⟩ := z
    exact ((f t).symm a).property.symm
  · funext z
    obtain ⟨t,a⟩ := z
    have hz := hq t ((f t).symm a)
    rw [Equiv.apply_symm_apply] at hz
    exact hz
  · funext z
    obtain ⟨t,a⟩ := z
    have hz := hr t ((f t).symm a)
    rw [Equiv.apply_symm_apply] at hz
    exact hz.symm
  · funext z
    obtain ⟨t,a⟩ := z
    have hz := hc t ((f t).symm a)
    rw [Equiv.apply_symm_apply] at hz
    exact hz.symm

variable [fin : Fintype β]
include fin in
theorem occ_finite (h : Represents G q Y color C r) (hu : u ∈ Cells.base p) :
    Finite (Occ Y u) := by
  let a : Cell A false γ := ⟨pattern A u,color u,Or.inl ⟨u,hu,rfl⟩⟩
  obtain ⟨e,_⟩ := indexed G q Y u color C r a h ⟨⟨hu,rfl⟩,rfl⟩
  have hi (i : Cell A false γ) (f : Occ Y u ≃ Live q i) : Finite (Occ Y u) := by
    exact Finite.of_injective f f.injective
  exact hi a e

end
end Erdos366.Leading

