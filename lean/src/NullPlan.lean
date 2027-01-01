import NullCost

/-! Set the two depths before varying the cutoff or row. Every compatible
plan can be given precisely these leaf shares, with no changes to its
scalar orders or its flag matrix. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
open Net
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {x y c d : K}
namespace Tail
variable {r k : ℕ}


theorem sizes (h N : ℕ) :
    ∃ r k : ℕ, 0 < r ∧ h ≤ copies r ∧ copies r ≤ 2*h+1 ∧
      4*N*copies r ≤ 2^k ∧ 2^k ≤ 2*max 1 (4*N*copies r) := by
  let r := prefixDepth (h+1)
  let k := prefixDepth (4*N*copies r)
  have h₁ : 2 ≤ 2^r ∧ h+1 ≤ 2^r ∧ 2^r ≤ 2 * max 1 (h+1) := prefix_size _
  have h₂ : 2 ≤ 2^k ∧ 4*N*copies r ≤ 2^k ∧ 2^k ≤ 2*max 1 (4*N*copies r) := prefix_size _
  have h₃ := count_eq r
  exact ⟨r,k,Nat.succ_pos _,by omega,by omega,h₂.2⟩

variable (H : Mesh) (hr : 0 < r) (hP : 1 ≤ Fintype.card P)
    (s : P → Aut K → ℝ → Prop) (b : Marks K P (Fin (2^k))) (f : S → Profile (Aut K))
    (hs : ∀ i, H.Step (bit (s i))) (hb : ∀ i j, H.Step (indicator b i j))
    (hf : ∀ j, H.Step (f j))
    (F : Plan x y n (fun i => combined r (bit (s i)) (counts b i)) f)

def inputs : Inputs x y P S (Leaves r k) n where
  mesh := H
  someRows := hP
  twoLeaves := capacity r k hr
  depth := depth r k
  positive := positive hr
  kraft := kraft r k
  marked := marks s b
  scalar := f
  leafStep i l := by
    cases l with
    | inl _ => exact hs i
    | inr j => exact hb i j
  scalarStep := hf
  flag := by
    rw [show counts (marks (r:=r) s b) = _ from funext (marked_count (r:=r) s b)]
    exact F

theorem plan_cost (i : P) :
    let D := inputs H hr hP s b f hs hb hf F
    leafCost D.build.data (Module.finrank ℚ K) (fieldDisc K) i -
      energy D.build.data (Module.finrank ℚ K) (fieldDisc K) (packet D.build.data i) =
    (copies r:ℝ)*((copies r:ℝ)+1) * H.value (bit (s i)) +
      (2:ℝ)^(r+k) * (∑ j, H.value (indicator b i j)) -
      H.value (combined r (bit (s i)) (counts b i)) := by
  intro D
  exact finite_cost D s b rfl rfl i

end Tail
end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
open Tail
#print axioms sizes
#print axioms plan_cost
