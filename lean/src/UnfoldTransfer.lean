import UnfoldLimits
import UnfoldTable

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

open Filter
open scoped Topology

theorem pair_normal {U V : Profile ℕ} (hu : TableStep M D U) (hv : TableStep M D V) :
    reflectedPair T D (tablePull T U) (tablePull T V) =
      (Module.finrank ℚ K:ℝ) * tablePair M D U V := by
  rw [finite_eq T (table_label T _) (table_label T _)
    ((table_step T D U).mpr hu) ((table_step T D V).mpr hv)]
  exact table_normal T D _ _ U V (fun _ _ => rfl) (fun _ _ => rfl)

theorem pair_limit {H : ℕ → Mesh} {U V : ℕ → Profile ℕ}
    (hu : ∀ n, TableStep M (H n) (U n)) (hv : ∀ n, TableStep M (H n) (V n)) :
    Tendsto (fun n => reflectedPair T (H n) (tablePull T (U n)) (tablePull T (V n))) atTop (𝓝 0) ↔
    Tendsto (fun n => tablePair M (H n) (U n) (V n)) atTop (𝓝 0) :=
  scale_limit (Module.finrank ℚ K:ℝ) (by exact_mod_cast Module.finrank_pos.ne')
    (fun n => pair_normal T (hu n) (hv n))

theorem from_table (h : TablePairs M) : SidePairs T := by
  intro X D hx hX ha hb d hd
  have hd' (n : ℕ) : TableStep M (D n) (pulseTable d (X n)) :=
    (table_step T _ _).mp (hd n)
  obtain ⟨hw,hf⟩ := h X D hx hX ha hb d hd'
  constructor
  · intro d' he
    have he' (n : ℕ) : TableStep M (D n) (pulseTable d' (X n)) :=
      (table_step T _ _).mp (he n)
    exact (pair_limit T hd' he').mpr (hw d' he')
  · intro s hs hg he
    obtain ⟨t,ht⟩ := table_exists T s hs
    rw [← ht] at hg he ⊢
    have he' (n : ℕ) := (table_step T _ _).mp (he n)
    exact (pair_limit T hd' (V:=fun _ => tableBit t) he').mpr (hf t ((table_step T _ _).mp hg) he')

theorem to_table (h : SidePairs T) : TablePairs M := by
  intro X D hx hX ha hb d hd
  obtain ⟨hw,hf⟩ := h X D hx hX ha hb d (fun n => (table_step T _ _).mpr (hd n))
  constructor
  · intro d' he
    exact (pair_limit T hd he).mp (hw d' (fun n => (table_step T _ _).mpr (he n)))
  · intro s hg he
    exact (pair_limit T hd (V:=fun _ => tableBit s) he).mp
      (hf (fun g => s (T.label g)) (table_label T (tableBit s))
        ((table_step T _ _).mpr hg) (fun n => (table_step T _ _).mpr (he n)))

theorem side_table : SidePairs T ↔ TablePairs M := ⟨to_table T, from_table T⟩

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.pair_normal
#print axioms Reflection.pair_limit
#print axioms Reflection.from_table
#print axioms Reflection.to_table
#print axioms Reflection.side_table
