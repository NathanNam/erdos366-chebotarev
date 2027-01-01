import BlockTop

/-! A test on any Plan, regardless of how the rows are constructed.
One label's active set cannot contain that of a projectively different
label at the highest symmetric cut. -/
namespace Global366.SlotEnergy.Component.SymBlock
open GainLink.Packet Submodule
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {K P S : Type} [Field K] [NumberField K] [Fintype P] [Fintype S]
  {n t : ℕ} {up : Bool} {x y c d : K} {a : P → Profile (Aut K)} {f : S → Profile (Aut K)}

omit [Fintype P] [Fintype S] in
theorem highest (D : Plan x y n a f) (hn : 0 < n) (g : Aut K) :
    Graded (priorities n D.r) (level K D.old (fun i => a i g 2) (peak n)) (D.r none) =
      span K {lastRow S n x y D.c D.d g} :=
  (D.grades g 2 (by norm_num) _ (peak_pos hn) _).trans
    (top_line D.unique x y D.c D.d g f n)

theorem separate (D : Plan x y n a f) (hn : 0 < n) (g h : Aut K)
    (hne : g.symm x*h.symm y ≠ g.symm y*h.symm x) :
    ∃ i, peak n ≤ a i g 2 ∧ a i h 2 < peak n := by
  by_contra! hab
  have hl : level K D.old (fun i => a i g 2) (peak n) ≤
      level K D.old (fun i => a i h 2) (peak n) := by
    apply span_mono
    rintro _ ⟨⟨i,hi⟩,rfl⟩
    exact ⟨⟨i,hab i hi⟩,rfl⟩
  apply hne
  apply same_line S (x:=x) (y:=y) (c:=D.c) (d:=D.d) hn g h
  rw [← highest D hn g,← highest D hn h]
  exact Submodule.map_mono (inf_le_inf_right _ hl)

theorem compatible_line {s : Residue n t up → Profile (Aut K)} {g₀ : Aut K}
    (hc : Compatible x y c d g₀ s) (hn : 0 < n) (g h : Aut K) :
    g.symm x*h.symm y = g.symm y*h.symm x := by
  have he (z : Aut K) :
      span K {lastRow (Residue n t up) n x y c d g₀} =
        span K {lastRow (Residue n t up) n x y c d z} := by
    rw [← top_line (priority_inj n t up) x y c d g₀ s n,
        ← top_line (priority_inj n t up) x y c d z s n]
    have hx := hc z 2 (by norm_num) (peak n) (peak_pos hn) (priority n t up none)
    have hh : topSpace (priority n t up) x y c d g₀ (finalOrders s n z 2) =
        span K {lastRow (Residue n t up) n x y c d g₀} := by
      let s' : Residue n t up → Profile (Aut K) := fun i _ u => s i z u
      exact top_line (priority_inj n t up) x y c d g₀ s' n
    exact ((top_line (priority_inj n t up) x y c d g₀ s n).trans hh.symm).trans hx
  exact same_line _ hn g h ((he g).symm.trans (he h)).le

end
end Global366.SlotEnergy.Component.SymBlock
open Global366.SlotEnergy.Component.SymBlock
#print axioms highest
#print axioms separate
#print axioms compatible_line
