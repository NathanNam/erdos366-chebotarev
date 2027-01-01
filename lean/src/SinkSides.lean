import CarryMesh

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {k t : ℕ}

abbrev Port := Bool × Fin 764

/-- The selected sides have a times their label equal to 1 or -1 modulo M. -/
structure Station (K : Type) [Field K] [NumberField K] (M : ℕ) where
  T : Slots K M
  a : ℕ
  pos : 0 < a
  lt : a < M

namespace Station
variable (A : Station K M)

def shift (i : Bool) := if i then A.a else M-A.a

def pulse (i : Port) : Pulse M where
  a := A.shift i.1
  positive := by have := A.pos; have := A.lt; unfold shift; split <;> omega
  below := by have := A.pos; have := A.lt; unfold shift; split <;> omega
  l := grid.z i.2.val
  r := grid.z (i.2.val+1)
  lower := by simp [grid]; positivity
  width := grid.increasing (show i.2.val ≤ 764 by omega) i.2.isLt (Nat.lt_succ_self _)
  upper := by
    have hh : i.2.val+1 ≤ grid.N := i.2.isLt
    exact (grid.increasing.monotoneOn hh (le_refl grid.N) hh).trans (by norm_num [grid])

def tag (g : Aut K) := A.a * A.T.label g % M

def side (g : Aut K) (b : Bool) := A.tag g = if b then 1 else M-1

theorem index_eq (g : Aut K) (i : Port) :
    A.T.index (A.pulse i) g = if i.1 then A.tag g else M - A.tag g := by
  let p : Port := (true,⟨0,by decide⟩)
  have ht : 0 < A.tag g := by
    have hn := (A.T.bounds (A.pulse p) g).1
    have he : 1 ≤ A.T.index (A.pulse p) g := by exact_mod_cast hn
    exact he
  have hm := A.T.prime.pos
  have hr : A.tag g < M := Nat.mod_lt _ hm
  change ((if i.1 then A.a else M-A.a) * A.T.label g) % M = _
  split
  · rfl
  · let x := (M-A.a)*A.T.label g
    have hx : (x % M + A.tag g) % M = 0 := by
      unfold tag
      rw [← Nat.add_mod,show x + A.a*A.T.label g = M*A.T.label g from by
        unfold x; rw [← add_mul,Nat.sub_add_cancel A.lt.le],Nat.mul_mod_right]
    have hy : x % M < M := Nat.mod_lt _ hm
    have hv : M ≤ x % M + A.tag g := by
      by_contra! hh
      rw [Nat.mod_eq_of_lt hh] at hx
      omega
    rw [Nat.mod_eq_sub_mod hv,Nat.mod_eq_of_lt (by omega)] at hx
    change x % M = _
    omega

theorem side_eq (g : Aut K) {b c : Bool} (hb : A.side g b) (hc : A.side g c) : b = c := by
  have := A.T.large
  cases b <;> cases c <;> simp [side] at hb hc ⊢ <;> omega

theorem wave_on {X u : ℝ} (hX : 192 ≤ X) (hu : u ∈ Set.Ico 0 192)
    (g : Aut K) (b : Bool) (hb : A.side g b) (i : Port) :
    A.T.wave (A.pulse i) X g u =
    if b = i.1 ∧ u ∈ Set.Ico (grid.z i.2.val) (grid.z (i.2.val+1)) then 1 else 0 := by
  rw [A.T.core _ hX hu, A.index_eq]
  unfold side at hb
  rw [hb]
  have hi : (192:ℝ) < (↑(M-1):ℝ) := by
    exact_mod_cast (show 192 < M-1 by have := A.T.large; omega)
  have ht : ¬ ((↑(M-1):ℝ) * (A.pulse i).l ≤ u) :=
    not_le.mpr (hu.2.trans (hi.trans_le (le_mul_of_one_le_right (by positivity) (A.pulse i).lower)))
  have he : M - (M-1) = 1 := by have := A.T.large; omega
  rcases i with ⟨c,j⟩
  cases b <;> cases c <;> simp [he,ht,Set.mem_Ico]
  all_goals rfl
end Station

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.index_eq
#print axioms Station.wave_on
