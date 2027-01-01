import SK168Read
import SK168WordsCell
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Read366 TrivSqZeroExt
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5600
variable {p : Nat.Primes} {F : Fontaine p}

theorem carries_J1 : CarriesWord F (J1 F) := by
  intro A s hs U z h
  exact A.jsingle hs U 0 (fun _ _ => trivial) h

theorem carries_J2 : CarriesWord F (J2 F) := by
  intro A s hs U z h
  exact A.jdouble hs U 0 (fun _ _ => trivial) h

theorem carries_J21 : CarriesWord F (J21 F) := by
  rintro A s hs U z ⟨u,v,hu,hv,e⟩
  exact ⟨u,v,carries_J2 A hs U hu,A.jsingle hs U 1 (A.ktwo hs U 0) hv,e⟩

theorem carries_J22 : CarriesWord F (J22 F) := by
  rintro A s hs U z ⟨u,v,hu,hv,e⟩
  exact ⟨u,v,carries_J2 A hs U hu,A.jdouble hs U 1 (A.ktwo hs U 0) hv,e⟩

theorem carries_J12 : CarriesWord F (J12 F) := by
  rintro A s hs U z ⟨u,v,hu,hv,e⟩
  exact ⟨u,v,carries_J1 A hs U hu,A.jdouble hs U 1 (A.kone hs U 0) hv,e⟩

theorem carries_J121 : CarriesWord F (J121 F) := by
  rintro A s hs U z ⟨u,v,b,hu,hv,hb,e⟩
  refine ⟨u,v,b,carries_J1 A hs U hu,A.jdouble hs U 1 (A.kone hs U 0) hv,
    A.jsingle hs U 2 ?_ hb,e⟩
  exact fun X h => ⟨A.kone hs U 0 X h.1,A.ktwo hs U 1 X h.2⟩

variable (A : LiftAction F) {s : ℂ_[p]}

/-- Direct order at any prime, with its original three cell endpoints. -/
theorem LiftAction.direct_eq (hs : IsAlgebraic ℚ s) (w : ℝ) :
    direct F (A.g s) w = direct F s w := by
  simp only [direct,A.word_cell hs carries_J1,A.word_cell hs carries_J2,
    A.word_cell hs carries_J21,A.word_cell hs carries_J22,
    A.word_cell hs carries_J12,A.word_cell hs carries_J121]

theorem LiftAction.zero_kernel (hs : IsAlgebraic ℚ s) (j : ℕ) (X : Col F) :
    K F j s X → K F j (A.g s) (A.col X) := by
  simpa only [K,K2,K1,map_one,one_pow] using A.ktwo hs 1 j X

theorem LiftAction.zero_first (hs : IsAlgebraic ℚ s) (j : ℕ) (X : Col F) :
    first F j 1 s X = 0 → first F j 1 (A.g s) (A.col X) = 0 := by
  simpa only [K1,map_one,one_pow] using A.kone hs 1 j X

theorem LiftAction.carry_A2 (hs : IsAlgebraic ℚ s) {a : ℝ} :
    A2 F s a → A2 F (A.g s) a :=
  A.double hs 0 (fun _ _ => trivial)

theorem LiftAction.carry_A21 (hs : IsAlgebraic ℚ s) {a : ℝ} :
    A21 F s a → A21 F (A.g s) a := by
  rintro ⟨u,v,hu,hv,e⟩
  exact ⟨u,v,A.carry_A2 hs hu,A.single hs 1 (A.zero_kernel hs 0) hv,e⟩

theorem LiftAction.carry_A22 (hs : IsAlgebraic ℚ s) {a : ℝ} :
    A22 F s a → A22 F (A.g s) a := by
  rintro ⟨u,v,hu,hv,e⟩
  exact ⟨u,v,A.carry_A2 hs hu,A.double hs 1 (A.zero_kernel hs 0) hv,e⟩

theorem LiftAction.carry_A12 (hs : IsAlgebraic ℚ s) {a : ℝ} :
    A12 F s a → A12 F (A.g s) a := by
  rintro ⟨u,v,hu,hv,e⟩
  exact ⟨u,v,A.double hs 1 (fun _ _ => trivial) hu,A.single hs 0 (A.zero_kernel hs 1) hv,e⟩

theorem LiftAction.carry_A121 (hs : IsAlgebraic ℚ s) {a : ℝ} :
    A121 F s a → A121 F (A.g s) a := by
  rintro ⟨u,v,w,hu,hv,hw,e⟩
  refine ⟨u,v,w,A.double hs 1 (fun _ _ => trivial) hu,A.single hs 0 (A.zero_kernel hs 1) hv,
    A.single hs 2 ?_ hw,e⟩
  exact fun X h => ⟨A.zero_kernel hs 1 X h.1,A.zero_first hs 0 X h.2⟩

/-- Transport all three costs of a simultaneous choice of columns. -/
theorem LiftAction.back_subset (hs : IsAlgebraic ℚ s) :
    backSet F s ⊆ backSet F (A.g s) := by
  unfold backSet
  split
  · rintro r ⟨a,b,t,ha,hb,ht,e⟩
    exact ⟨a,b,t,A.carry_A22 hs ha,A.carry_A21 hs hb,A.carry_A121 hs ht,e⟩
  · rintro r ⟨a,b,t,ha,hb,ht,e⟩
    exact ⟨a,b,t,A.carry_A2 hs ha,A.carry_A21 hs hb,A.carry_A12 hs ht,e⟩

/-- The reverse inclusion uses the inverse action. Neither lower
boundedness nor attainment is needed to compare the infima. -/
theorem LiftAction.back_eq (hs : IsAlgebraic ℚ s) :
    back F (A.g s) = back F s := by
  unfold back
  apply congrArg sInf
  refine Set.Subset.antisymm ?_ (A.back_subset hs)
  have hg : IsAlgebraic ℚ (A.g s) := hs.algHom A.g.toRingHom.toRatAlgHom
  simpa only [LiftAction.inv,RingEquiv.symm_apply_apply] using A.inv.back_subset hg

end
end Global366.SlotEnergy

#print axioms Global366.SlotEnergy.carries_J1
#print axioms Global366.SlotEnergy.carries_J2
#print axioms Global366.SlotEnergy.carries_J21
#print axioms Global366.SlotEnergy.carries_J22
#print axioms Global366.SlotEnergy.carries_J12
#print axioms Global366.SlotEnergy.carries_J121
#print axioms Global366.SlotEnergy.LiftAction.direct_eq
#print axioms Global366.SlotEnergy.LiftAction.zero_kernel
#print axioms Global366.SlotEnergy.LiftAction.zero_first
#print axioms Global366.SlotEnergy.LiftAction.carry_A2
#print axioms Global366.SlotEnergy.LiftAction.carry_A21
#print axioms Global366.SlotEnergy.LiftAction.carry_A22
#print axioms Global366.SlotEnergy.LiftAction.carry_A12
#print axioms Global366.SlotEnergy.LiftAction.carry_A121
#print axioms Global366.SlotEnergy.LiftAction.back_subset
#print axioms Global366.SlotEnergy.LiftAction.back_eq
