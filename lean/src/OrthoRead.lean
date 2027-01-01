import OrthoEnd

/-! Transport the *guide*, before cutting. Right multiplication by a
triangular matrix need not commute with taking an active minor. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}


omit [NumberField K] in
theorem shift_cut (q : Fin (n+1) → ℕ) (a : K) (σ : K →+* ℂ) (k : ℕ) :
    Built ((Chain.cut (shift n a) q k (Equiv.refl _)).map σ) := by
  apply Built.upper
  · intro i j h
    change σ (powerMatrix n 1 0 a 1 i.val j.val) = 0
    rw [powerMatrix,Matrix.of_apply,entry_triangular n i.val.val j.val.val 1 a 1 h,map_zero]
  · intro i
    change ‖σ (powerMatrix n 1 0 a 1 i.val i.val)‖ = 1
    simp [powerMatrix,entry_diag]

omit [NumberField K] in
def shiftGuide (q : Fin (n+1) → ℕ) (h : Monotone q) (a : K) (σ : K →+* ℂ) :
    Guide (shift n a) q q (fun _ => 0) σ where
  e := Equiv.refl _
  C := shift n (-a)
  orders _ := rfl
  support i j hij := by
    have hl : j < i := lt_of_not_ge (fun he => hij.not_ge (h he))
    exact entry_triangular n i.val j.val 1 (-a) 1 hl
  built := shift_cut q (-a) σ
  lead i j _ := by
    rw [shift_cancel,Matrix.one_apply]
    by_cases h : i=j <;> simp [h]

variable {S : Type} [Fintype S] [DecidableEq S]

omit [NumberField K] [Fintype S] in
theorem internal (r : Option S → ℕ) (B : Matrix (Fin (n+1)) (Fin (n+1)) K) :
    Internal (blockRank _ r) (liftBasis S B) := by
  rintro (i|i) (j|j) h
  · exact (h rfl).elim
  · rfl
  · rfl
  · have hij : i ≠ j := by rintro rfl; exact h rfl
    simp [liftBasis,hij]

omit [NumberField K] in
def right_mix {M : Matrix (Coord n S) (Coord n S) K}
    {q : Coord n S → ℕ} {o : Fin (n+1) → ℕ} {b : S → ℕ} {r : Option S → ℕ}
    {σ : K →+* ℂ} (D : Guide M q (Sum.elim o b) (blockRank _ r) σ)
    (ho : Monotone o) (a : K) :
    Guide (M * liftBasis S (shift n a)) q (Sum.elim o b) (blockRank _ r) σ :=
  D.act ((shiftGuide o ho a σ).pad b (blockRank _ r) (fun _ _ _ => le_rfl))
    (fun _ _ h => h) (internal r (shift n (-a))) (internal r _)

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho

#print axioms shift_cut
#print axioms right_mix
