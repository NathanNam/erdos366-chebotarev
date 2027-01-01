import UnfoldFinite

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace Reflection

def tableR (M : ℕ) (X : Profile ℕ) :=
  avg M (fun a => ∫ u in Set.Ioi (0:ℝ), (X a u:ℝ)/u^2)

def tableB (M : ℕ) (X : Profile ℕ) :=
  avg M (fun a => ∫ u in Set.Ioi (0:ℝ), (X a u:ℝ)/u)

def tableGrid (D : Mesh) (X : Profile ℕ) (a m : ℕ) := (X a (D.z m) : ℝ)

def tableArch (M : ℕ) (D : Mesh) (X Y : Profile ℕ) :=
  avg M (fun a =>
    mixed D (tableGrid D X a) (tableGrid D Y a)
    - mirror D (tableGrid D X (M-a)) (tableGrid D Y a)
    - mirror D (tableGrid D Y a) (tableGrid D X (M-a)))

def tableSample (X : Profile ℕ) (w : ℝ) (a : ℕ) := (X a w : ℝ)

def tableSlice (M : ℕ) (D : Mesh) (X Y : Profile ℕ) (p : Nat.Primes) (r : ℕ) :=
  (1/(p.val:ℝ)^r) * ∫ w in Set.Ico (D.z 0) (D.z D.N/(p.val:ℝ)^r),
    kernel M p 0 (tableSample X) (tableSample Y) r w / w^2

def tableContact (M : ℕ) (D : Mesh) (X Y : Profile ℕ) :=
  ∑ p ∈ contributing M D, Real.log p.val *
    ∑ r ∈ range (D.M+1), tableSlice M D X Y p r

/-- The field-normalized pairing uses only the mesh and the label data. -/
def tablePair (M : ℕ) (D : Mesh) (X Y : Profile ℕ) : ℝ :=
  (tableArch M D X Y + (tableB M X * tableR M Y + tableB M Y * tableR M X) -
    tableContact M D X Y) / 2

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

omit [IsGalois ℚ K] in
theorem table_read (T : Slots K M) {x : Prof K} {X : Profile ℕ}
    (hx : ∀ g u, x g u = X (T.label g) u) (w : ℝ) (a : ℕ) (ha : a ∈ Ico 1 M) :
    samples T x w a = tableSample X w a := by
  obtain ⟨g,rfl⟩ := T.onto a (mem_Ico.mp ha).1 (mem_Ico.mp ha).2
  unfold samples Slots.sample tableSample
  rw [hx,Function.invFun_eq (f := T.label) ⟨g,rfl⟩]

end Reflection

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.tablePair
#print axioms Reflection.table_read
