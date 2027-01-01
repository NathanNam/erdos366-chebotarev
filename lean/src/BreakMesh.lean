import GridTrace

/-! A finite set of real breakpoints produces a mesh with exact endpoints.
Half-open cells ensure each jump belongs to the interval on its right. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

def Uncut (D : Mesh) (s : Finset ℝ) : Prop :=
  ∀ m, m < D.N → ∀ u ∈ Set.Ico (D.z m) (D.z (m+1)), ∀ t ∈ s, t ≤ u → t ≤ D.z m

theorem mesh_of_breaks {X : ℝ} (hx : 1 ≤ X) (s : Finset ℝ) :
    ∃ D : Mesh, D.z 0 = 1 ∧ D.z D.N = X ∧ Uncut D s := by
  let t := (insert 1 (insert X s)).filter (fun y => 1 ≤ y ∧ y ≤ X)
  have ht : ∀ y ∈ t, 1 ≤ y ∧ y ≤ X := fun _ h => (mem_filter.mp h).2
  have h1 : (1:ℝ) ∈ t := mem_filter.mpr ⟨by simp, le_rfl, hx⟩
  have he : X ∈ t := mem_filter.mpr ⟨by simp, hx, le_rfl⟩
  let n := t.card-1
  have hp := card_pos.mpr (show t.Nonempty from ⟨1,h1⟩)
  have hcard : t.card = n+1 := by dsimp [n]; omega
  let z := fun m : ℕ => if h : m ≤ n then t.orderEmbOfFin hcard ⟨m,Nat.lt_succ_of_le h⟩ else X
  have hz (m : ℕ) (hm : m ≤ n) : z m ∈ t := by
    simp only [z,dite_eq_left hm]
    apply orderEmbOfFin_mem
  have hi : StrictMonoOn z (Set.Iic n) := by
    intro i hi j hj hij
    simp only [Set.mem_Iic] at hi hj
    simp only [z,dite_eq_left hi,dite_eq_left hj]
    exact (t.orderEmbOfFin hcard).strictMono (show (⟨i,_⟩ : Fin (n+1)) < ⟨j,_⟩ from hij)
  have enum (x : ℝ) (h : x ∈ t) : ∃ i ≤ n, z i = x := by
    have hr : x ∈ Set.range (t.orderEmbOfFin hcard) := by rw [range_orderEmbOfFin]; exact h
    obtain ⟨⟨i,hi⟩,hix⟩ := hr
    refine ⟨i,Nat.le_of_lt_succ hi,?_⟩
    simpa only [z,dite_eq_left (Nat.le_of_lt_succ hi)] using hix
  have hz0 : z 0 = 1 := by
    obtain ⟨i,hi',hix⟩ := enum 1 h1
    exact le_antisymm ((hi.monotoneOn (Nat.zero_le n) hi' (Nat.zero_le i)).trans hix.le)
      (ht _ (hz 0 (Nat.zero_le _))).1
  have hzn : z n = X := by
    obtain ⟨i,hi',hix⟩ := enum X he
    exact le_antisymm (ht _ (hz n le_rfl)).2 (hix.ge.trans (hi.monotoneOn hi' (show n ≤ n from le_rfl) hi'))
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt X (show (1:ℝ) < 2 by norm_num)
  let D : Mesh := ⟨n,z,M,by rw [hz0]; norm_num,hi,by rw [hzn,hz0,one_mul]; exact hM.le⟩
  refine ⟨D,hz0,hzn,?_⟩
  intro m hm u hu x hxs hxu
  change m < n at hm
  change u ∈ Set.Ico (z m) (z (m+1)) at hu
  change x ≤ z m
  by_cases h : x ≤ 1
  · exact h.trans (ht _ (hz m hm.le)).1
  have hxX := hxu.trans (hu.2.le.trans (ht _ (hz (m+1) hm)).2)
  obtain ⟨i,hi',rfl⟩ := enum x (mem_filter.mpr ⟨by simp [hxs],(lt_of_not_ge h).le,hxX⟩)
  have him : i ≤ m := by
    by_contra! hlt
    exact (not_lt.mpr (hi.monotoneOn hm hi' hlt)) (hxu.trans_lt hu.2)
  exact hi.monotoneOn hi' hm.le him

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail

#print axioms mesh_of_breaks
