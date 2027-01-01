import BreakCarry
import CarryPolar

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {G : Type} {H : Mesh}

/-- The actual action on a primitive M-th root. -/
structure Slots (K : Type) [Field K] [NumberField K] (M : ℕ) where
  prime : M.Prime
  large : 193 < M
  root : K
  orderM : IsPrimitiveRoot root M
  label : Aut K → ℕ
  pos : ∀ g, 0 < label g
  lt : ∀ g, label g < M
  act : ∀ g, g root = root ^ (label g)
  onto : ∀ j, 0 < j → j < M → ∃ g, label g = j

/-- The source coefficient c is the negative of a. -/
structure Pulse (M : ℕ) where
  a : ℕ
  positive : 0 < a
  below : a < M
  l : ℝ
  r : ℝ
  lower : 1 ≤ l
  width : l < r
  upper : r ≤ 192

variable {M : ℕ}
def Slots.index (T : Slots K M) (d : Pulse M) (g : Aut K) := d.a * T.label g % M
def Slots.wave (T : Slots K M) (d : Pulse M) (X : ℝ) :=
  truncatedAt M (fun g => (T.index d g:ℝ)) d.l d.r X
def Slots.fill (T : Slots K M) (d : Option (Pulse M)) (X : ℝ) : Prof K :=
  d.elim 0 (fun v => T.wave v X)

variable (T : Slots K M)
omit [IsGalois ℚ K] in
theorem Slots.bounds (d : Pulse M) (g : Aut K) :
    1 ≤ (T.index d g : ℝ) ∧ (T.index d g : ℝ) < M := by
  have hp : T.index d g ≠ 0 := by
    intro h
    have hd : M ∣ d.a * T.label g := Nat.dvd_of_mod_eq_zero h
    rcases T.prime.dvd_mul.mp hd with hl|hr
    · exact d.below.not_ge (Nat.le_of_dvd d.positive hl)
    · exact (T.lt g).not_ge (Nat.le_of_dvd (T.pos g) hr)
  have h : 1 ≤ T.index d g := by omega
  have hu : T.index d g < M := Nat.mod_lt _ T.prime.pos
  exact ⟨by exact_mod_cast h,by exact_mod_cast hu⟩

omit [IsGalois ℚ K] in
theorem Slots.fill_binary (d : Option (Pulse M)) (X : ℝ) (g : Aut K) (u : ℝ) :
    T.fill d X g u ≤ 1 := by
  cases d with
  | none => exact Nat.zero_le 1
  | some v => exact truncated_binary _ _ _ _ _ _ _

omit [IsGalois ℚ K] in
theorem Slots.core (d : Pulse M) {X u : ℝ} (hx : 192 ≤ X) (hu : u ∈ Set.Ico 0 192)
    (g : Aut K) : T.wave d X g u =
      if (T.index d g:ℝ)*d.l ≤ u ∧ u < (T.index d g:ℝ)*d.r then 1 else 0 := by
  have hh : (193:ℝ) < M := by exact_mod_cast T.large
  exact truncated_core _ g (by linarith) (T.bounds d g).1 (T.bounds d g).2
    d.lower d.width hu.1 (by linarith [hu.2]) (hu.2.trans_le hx)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Slots.bounds
#print axioms Slots.core
#print axioms Slots.fill_binary
