import SK171Tiles

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField MeasureTheory Finset
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- The left-endpoint samples recover the positive part pointwise.
In particular the rightmost mesh endpoint contributes nothing. -/
private theorem mesh_sample_sum {G : Type} {D : Mesh} {q : GainLink.Packet.Profile G}
    (h : D.Step q) (g : G) (t : ℝ) :
    (∑ m : Fin D.N, (Set.Ico (D.z m.val) (D.z (m.val+1))).indicator
        (fun _ => (q g (D.z m.val) : ℝ)) t) =
      (Set.Ioi (0:ℝ)).indicator (fun u => (q g u : ℝ)) t := by
  have inc {a b : ℕ} (hab : a ≤ b) (hb : b ≤ D.N) : D.z a ≤ D.z b :=
    D.increasing.monotoneOn (hab.trans hb) hb hab
  by_cases ht : t ∈ Set.Ico (D.z 0) (D.z D.N)
  · obtain ⟨m,hm,hm'⟩ := Component.mesh_cell D ht
    rw [sum_eq_single_of_mem (⟨m,hm⟩ : Fin D.N) (mem_univ _),
      Set.indicator_of_mem (Set.mem_Ioi.mpr (D.positive.trans_le ht.1)),
      h.on_cell g m hm t hm']
    · exact Set.indicator_of_mem hm' _
    intro k _ hk
    refine Set.indicator_of_notMem (fun hkt => ?_) _
    have hn : k.val ≠ m := fun hkm => hk (Fin.ext hkm)
    rcases lt_or_gt_of_ne hn with hkm | hmk
    · exact hkt.2.not_ge ((inc hkm hm.le).trans hm'.1)
    · exact hm'.2.not_ge ((inc hmk k.isLt.le).trans hkt.1)
  · rw [sum_eq_zero]
    · by_cases hp : t ∈ Set.Ioi (0:ℝ)
      · rw [Set.indicator_of_mem hp,h.off_grid g t hp ht,Nat.cast_zero]
      · exact (Set.indicator_of_notMem hp _).symm
    intro k _
    exact Set.indicator_of_notMem (fun hkt => ht
      ⟨(inc (Nat.zero_le _) k.isLt.le).trans hkt.1,
        hkt.2.trans_le (inc k.isLt le_rfl)⟩) _

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (i : ↥d.positiveMass) (p' : Nat.Primes)

/-- Restriction to positive cells omits only zero summands. -/
theorem tileMassAt (t : ℝ) :
    Erdos366.Cells.mass (tileBands d i p') (tileOrder d i) t =
      ∑ g : Gal(E/ℚ), (Set.Ioi (0:ℝ)).indicator
        (fun u => (counts d.marked i.val g u : ℝ)) t := by
  let Q (j : Gal(E/ℚ) × Fin d.mesh.N) := counts d.marked i.val j.1 (d.mesh.z j.2.val)
  let f (j : Gal(E/ℚ) × Fin d.mesh.N) :=
    (Set.Ico (d.mesh.z j.2.val) (d.mesh.z (j.2.val+1))).indicator (fun _ => (Q j : ℝ)) t
  have hs := Fintype.sum_subtype_add_sum_subtype (fun j => 0 < Q j) f
  have hz : (∑ j : {j // ¬0 < Q j}, f j.val) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    have hj : Q j.val = 0 := Nat.eq_zero_of_not_pos j.property
    simp [f,hj,Set.indicator]
  rw [hz,add_zero,Fintype.sum_prod_type] at hs
  exact hs.trans (sum_congr rfl fun g _ => mesh_sample_sum (d.step i.val) g t)

/-- Inverse mass of the actual family, with no change of normalization. -/
theorem tileMass :
    Erdos366.Scalar.inverseMass (tileBands d i p') (tileOrder d i) =
      Global366.GainLink.Packet.R (counts d.marked i.val) := by
  unfold Erdos366.Scalar.inverseMass Global366.GainLink.Packet.R
  rw [← integral_finsetSum univ (fun g _ => Mesh.intR (d.step i.val) g),
    ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  rw [tileMassAt]
  by_cases ht : t ∈ Set.Ioi (0:ℝ)
  · simp only [Set.indicator_of_mem ht,sum_div]
  · simp only [Set.indicator_of_notMem ht,sum_const_zero,zero_div]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tileMassAt
#print axioms Erdos366.Skeleton.Neutral.tileMass
