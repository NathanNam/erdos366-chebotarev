import SK168Norm
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Read366 TrivSqZeroExt
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5600
variable {p : Nat.Primes} {F : Fontaine p}

variable (A : LiftAction F) {s : ℂ_[p]}

theorem LiftAction.value_move (hs : IsAlgebraic ℚ s) (R : F.A) (j : ℕ) (X : Col F) :
    Read366.value F j (A.e R) (A.g s) (A.col X) =
      A.onDual j (Read366.value F j R s X) := by
  simp only [Read366.value,LiftAction.col,map_add,map_mul,A.on_shifted,A.algebraic j hs]

theorem LiftAction.first_move (hs : IsAlgebraic ℚ s) (R : F.A) (j : ℕ) (X : Col F) :
    first F j (A.e R) (A.g s) (A.col X) = A.g (first F j R s X) := by
  rw [first,A.value_move hs,A.fst_move];rfl

theorem LiftAction.second_move (hs : IsAlgebraic ℚ s) (R : F.A) (j : ℕ) (X : Col F)
    (hx : first F j R s X = 0) :
    ‖second F j (A.e R) (A.g s) (A.col X)‖ = ‖second F j R s X‖ := by
  rw [second,second,norm_neg,norm_neg,A.value_move hs,A.snd_move j _ hx]

theorem LiftAction.kone (hs : IsAlgebraic ℚ s) (U : F.A) (j : ℕ) (X : Col F) :
    K1 F s U j X → K1 F (A.g s) (A.e U) j (A.col X) := by
  unfold K1
  intro h
  rw [← map_pow,A.first_move hs,h,map_zero]

theorem LiftAction.ktwo (hs : IsAlgebraic ℚ s) (U : F.A) (j : ℕ) (X : Col F) :
    K2 F s U j X → K2 F (A.g s) (A.e U) j (A.col X) := by
  rintro ⟨h,k⟩
  refine ⟨A.kone hs U j X h,?_⟩
  rw [← norm_eq_zero,← map_pow,A.second_move hs _ j X h,k,norm_zero]

theorem LiftAction.rep (hs : IsAlgebraic ℚ s) (U : F.A) (j : ℕ) (X : Col F)
    {z : DualNumber ℂ_[p]} (hz : Represents F j U s X z) :
    Represents F j (A.e U) (A.g s) (A.col X) (A.onDual j z) := by
  unfold Represents at *
  rw [← map_pow,A.value_move hs,← hz,map_mul,A.on_shifted]

theorem LiftAction.jsingle (hs : IsAlgebraic ℚ s) (U : F.A) (j : ℕ)
    {H H' : Col F → Prop} (hh : ∀ X, H X → H' (A.col X)) {a : ℝ} :
    JSingle F s U j H a → JSingle F (A.g s) (A.e U) j H' a := by
  rintro ⟨X,z,hx,hz,h⟩
  exact ⟨A.col X,A.onDual j z,hh _ hx,A.rep hs U j X hz,by rw [A.fst_move]; exact A.vexact h⟩

theorem LiftAction.jdouble (hs : IsAlgebraic ℚ s) (U : F.A) (j : ℕ)
    {H H' : Col F → Prop} (hh : ∀ X, H X → H' (A.col X)) {a : ℝ} :
    JDouble F s U j H a → JDouble F (A.g s) (A.e U) j H' a := by
  rintro ⟨X,Y,z,y,hx,hy,hz,hv,hk,h⟩
  refine ⟨A.col X,A.col Y,A.onDual j z,A.onDual j y,hh _ hx,hh _ hy,
    A.rep hs U j X hz,A.rep hs U j Y hv,by rw [A.fst_move,hk,map_zero],?_⟩
  rw [VExact,norm_mul,A.fst_move,A.norm,norm_neg,A.snd_move j y hk]
  simpa only [VExact,norm_mul,norm_neg] using h

theorem LiftAction.single (hs : IsAlgebraic ℚ s) (j : ℕ)
    {H H' : Col F → Prop} (hh : ∀ X, H X → H' (A.col X)) {a : ℝ} :
    Single F j s H a → Single F j (A.g s) H' a := by
  rintro ⟨X,hx,h⟩
  refine ⟨A.col X,hh _ hx,?_⟩
  rw [← map_one A.e,A.first_move hs]
  exact A.vexact h

theorem LiftAction.double (hs : IsAlgebraic ℚ s) (j : ℕ)
    {H H' : Col F → Prop} (hh : ∀ X, H X → H' (A.col X)) {a : ℝ} :
    Double F j s H a → Double F j (A.g s) H' a := by
  rintro ⟨X,Y,hx,hy,hk,h⟩
  refine ⟨A.col X,A.col Y,hh _ hx,hh _ hy,?_,?_⟩
  · rw [← map_one A.e,A.first_move hs,hk,map_zero]
  · rw [VExact,← map_one A.e,norm_mul,A.first_move hs,A.norm,A.second_move hs _ j Y hk]
    simpa only [VExact,norm_mul] using h

end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.LiftAction.value_move
#print axioms Global366.SlotEnergy.LiftAction.first_move
#print axioms Global366.SlotEnergy.LiftAction.second_move
#print axioms Global366.SlotEnergy.LiftAction.kone
#print axioms Global366.SlotEnergy.LiftAction.ktwo
#print axioms Global366.SlotEnergy.LiftAction.rep
#print axioms Global366.SlotEnergy.LiftAction.jsingle
#print axioms Global366.SlotEnergy.LiftAction.jdouble
#print axioms Global366.SlotEnergy.LiftAction.single
#print axioms Global366.SlotEnergy.LiftAction.double
