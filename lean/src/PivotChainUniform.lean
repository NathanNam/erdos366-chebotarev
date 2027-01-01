import PivotChainGrade

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census.Pivot
open Chain
variable {I J : Type} {k v : ℕ}

set_option maxRecDepth 3200
set_option maxHeartbeats 4900000
variable (T : Slots K M)

theorem shape (n j k : ℕ) : Shape T n j k := by
  intro hk X hX g u v _ W b a p o R e f
  obtain ⟨C⟩ := on_batch T hk hX g u.val v n j
  exact four_of_order R e f C.p (rowsEquiv C e) (colsEquiv C e f) (fun _ => rfl) (fun _ => rfl)

theorem equal_counts (he : Even n) (hj : 0 < j) (k : ℕ) : agrees T n j k := by
  intro hk X hX g u v hv W
  obtain ⟨f⟩ := Actual.equivalent _ _ _ (fixed_levels T he hj hk hX g u hv)
  exact Fintype.card_congr f.symm

theorem grade (he : Even n) (hj : 0 < j) (k : ℕ) : GradeLift T n j k :=
  lift_of_agrees T (equal_counts T he hj k)

theorem every_shape : AllShapes := by
  intro F ff nf gf p T n j k _ _ _ _
  exact shape T n j k

theorem every_grade : AllGrades := by
  intro F ff nf gf p T n j k he _ hj _
  exact grade T he hj k

theorem every_minor : AllMinors := all_minors every_shape

theorem block_at (A : ℤ) : BlockAt A := blocks every_grade every_minor A

theorem geometry_at (A : ℤ) : Geometry A := geometry (block_at A)

end Census.Pivot
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.Pivot.shape
#print axioms Census.Pivot.equal_counts
#print axioms Census.Pivot.grade
#print axioms Census.Pivot.every_shape
#print axioms Census.Pivot.every_grade
#print axioms Census.Pivot.every_minor
#print axioms Census.Pivot.block_at
#print axioms Census.Pivot.geometry_at
