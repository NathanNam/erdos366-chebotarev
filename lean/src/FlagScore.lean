import FlagReader
import FlagMinor
import FlagBuild

/-! The metric defect computed solely by active packet minors. Reindexing
is arbitrary and lift choices never enter the explicit formula. -/
namespace Global366.SlotEnergy.Component
open GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {K P S : Type} [Field K] [NumberField K] [Fintype P] [Fintype S]
  {n : ℕ} {x y : K} {q : P → Profile (Aut K)} {f : S → Profile (Aut K)}
  {r : RowSystem K P S n q f}

abbrev Pairing (q : P → ℕ) (o : Coord n S → ℕ) (k : ℕ) :=
  {i // k ≤ o i} ≃ {j // k ≤ q j}

def genericDet {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V]
    (old : I → V) (e : J ≃ I) (read : J → V →ₗ[K] K) :=
  (minor old e read).det

def rawDet (old : P → Coord n S → K) (x y c d : K) (g : Aut K)
    (q : P → ℕ) (o : Coord n S → ℕ) (k : ℕ) (e : Pairing q o k) :=
  genericDet (atLevel q old k) e (fun j => readAt x y c d g j.val)

theorem at_cut (T : Triangular r x y) (g : Aut K) (u : ℝ) (hu : 0 < u)
    (k : ℕ) (hk : 0 < k)
    (e : Pairing (fun j => q j g u) (finalOrders f n g u) k) :
    let v := rawDet r.packetRows x y T.c T.d g (fun j => q j g u) (finalOrders f n g u) k e
    v ≠ 0 ∧ RowSystem.avgLog (r.levelDet g u k) = -RowSystem.avgLog v := by
  let read := fun j : {i // k ≤ finalOrders f n g u i} => readAt x y T.c T.d g j.val
  let p := fun j : {i // k ≤ finalOrders f n g u i} => T.priority (block j.val)
  have h (i j) (hij : p i ≤ p j) :
      read j (r.finalRows g u i.val) = @ite K (i = j) (Classical.propDecidable _) 1 0 := by
    unfold read
    rw [read_active T g hu i.val j.val (hk.trans_le i.property) hij]
    by_cases h : i = j
    · rw [ite_eq_left h,ite_eq_left (congrArg Subtype.val h)]
    · rw [ite_eq_right h,ite_eq_right (mt Subtype.ext h)]
  dsimp only
  rw [RowSystem.levelDet,dite_eq_left hu,dite_eq_left hk]
  exact ⟨minor_ne_zero (r.basis g u hu k hk) read p h e,
    minor_log (r.basis g u hu k hk) read p h e⟩

def rawSlot (old : P → Coord n S → K) (x y c d : K) (g : Aut K)
    (q : P → ℕ) (o : Coord n S → ℕ) (e : ∀ k, 0 < k → Pairing q o k) :=
  -∑ k ∈ range (univ.sup q),
    RowSystem.avgLog (rawDet old x y c d g q o (k+1) (e (k+1) (Nat.succ_pos _)))

theorem at_slot (T : Triangular r x y) (g : Aut K) (u : ℝ) (hu : 0 < u)
    (e : ∀ k, 0 < k → Pairing (fun j => q j g u) (finalOrders f n g u) k) :
    r.slotLog g u = rawSlot r.packetRows x y T.c T.d g (fun j => q j g u)
      (finalOrders f n g u) e := by
  rw [RowSystem.slotLog,rawSlot,← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  exact (at_cut T g u hu _ (Nat.succ_pos k) (e _ (Nat.succ_pos k))).2

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.at_cut
#print axioms Global366.SlotEnergy.Component.at_slot
