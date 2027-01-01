import SK1692End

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


open Erdos366.Rho Erdos366.MarkerGate
open Global366.GainLink.Packet
open Set
variable {v : FinPlace E} {κ : ℝ}
theorem frame1781 {β : Type} [Finite β] (q : Nat.Primes) (J : ℕ)
    (topMin : ℝ) (leaves : β → ℝ) (N₀ : ℕ) (p₀ : ℕ → ℕ) (r₀ : ℕ → ℕ → ℕ)
    (ok : ℕ → ℕ → ℕ → Prop)
    (cofinal : ∀ᶠ N : ℕ in atTop, ∀ l m : ℕ, J + N - 1 ≤ l →
      l < m → N ≤ q.val ^ (m - l) → ok N l m) :
    ∃ N l m : ℕ, 1 ≤ N ∧ N₀ ≤ N ∧ p₀ N ≤ l ∧ r₀ N l ≤ m ∧
      J + N - 1 ≤ l ∧ l < m ∧ N ≤ q.val ^ (m - l) ∧
      topMin ≤ top q N l m ∧ (∀ i, leaves i ≤ top q N l m) ∧ ok N l m := by
  obtain ⟨cut,pos,large⟩ := precision q topMin leaves
  obtain ⟨N, hN, hi, ready⟩ :=
    ((eventually_ge_atTop cut).and ((eventually_ge_atTop N₀).and cofinal)).exists
  let l := max (J + N - 1) (p₀ N)
  obtain ⟨s, hs, hs'⟩ := (large N hN l).1
  let m := max s (r₀ N l)
  have sm : s ≤ m := le_max_left _ _
  have power : N ≤ q.val ^ (m-l) :=
    hs'.trans (Nat.pow_le_pow_right q.prop.pos (Nat.sub_le_sub_right sm l))
  obtain ⟨topBound,leafBound⟩ := (large N hN l).2 m power
  exact ⟨N,l,m,pos.trans hN,hi,le_max_right _ _,le_max_right _ _,
    le_max_left _ _,hs.trans_le sm,power,topBound,leafBound,
    ready l m (le_max_left _ _) (hs.trans_le sm) power⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.frame1781
