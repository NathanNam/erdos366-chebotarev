import ReflectPairs

/-! The exact step and test conditions on the finite set of labels. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] {M : ℕ}

namespace Reflection
variable (T : Slots K M)

def tablePull (X : Profile ℕ) : Prof K := fun g => X (T.label g)

def TableStep (M : ℕ) (D : Mesh) (X : Profile ℕ) : Prop :=
  ∀ a ∈ Ico 1 M, D.Step (fun _ : Unit => X a)

def pulseTable (d : Pulse M) (L : ℝ) : Profile ℕ :=
  truncatedAt M (fun a => (↑(d.a*a%M):ℝ)) d.l d.r L

def tableBit (s : ℕ → ℝ → Prop) : Profile ℕ :=
  fun a w => if s a w then 1 else 0

theorem table_step (D : Mesh) (X : Profile ℕ) :
    D.Step (tablePull T X) ↔ TableStep M D X := by
  constructor
  · intro h a ha
    obtain ⟨g,rfl⟩ := T.onto a (mem_Ico.mp ha).1 (mem_Ico.mp ha).2
    exact ⟨D.positive,D.increasing,fun _ => h.on_cell g,fun _ => h.off_grid g⟩
  · intro h
    have hmem (g : Aut K) : T.label g ∈ Ico 1 M := mem_Ico.mpr ⟨T.pos g,T.lt g⟩
    exact ⟨D.positive,D.increasing,fun g => (h _ (hmem g)).on_cell (),
      fun g => (h _ (hmem g)).off_grid ()⟩

theorem table_label (X : Profile ℕ) : LabelProfile T (tablePull T X) := by
  intro w g h he
  change (X (T.label g) w:ℝ) = ↑(X (T.label h) w)
  rw [he]

theorem table_sample (X : Profile ℕ) {a : ℕ} (ha : a ∈ Ico 1 M) (w : ℝ) :
    T.sample (tablePull T X) a w = (X a w:ℝ) := by
  obtain ⟨g,rfl⟩ := T.onto a (mem_Ico.mp ha).1 (mem_Ico.mp ha).2
  exact T.sample_at (table_label T X) g w

theorem table_wave (d : Pulse M) (L : ℝ) :
    tablePull T (pulseTable d L) = T.wave d L := rfl

theorem table_bit (s : ℕ → ℝ → Prop) :
    tablePull T (tableBit s) = bit (fun g => s (T.label g)) := rfl

theorem table_exists (s : Aut K → ℝ → Prop) (hs : LabelProfile T (bit s)) :
    ∃ t : ℕ → ℝ → Prop, tablePull T (tableBit t) = bit s := by
  refine ⟨fun a => s (Function.invFun T.label a),?_⟩
  funext g w
  exact Nat.cast_injective (R:=ℝ) (T.sample_at hs g w)

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.table_step
#print axioms Reflection.table_label
#print axioms Reflection.table_sample
#print axioms Reflection.table_wave
#print axioms Reflection.table_bit
#print axioms Reflection.table_exists
