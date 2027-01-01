import CrossCover

/-! Every incoming line, even a later one, sees the same order
on the trace intervals beyond the support of the reciprocal flag. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Net

theorem flat_incoming (x y c d : K) (A : Net K Z n) (v : State Z n)
    (es : List (Event (Aut K))) (z : Z) (hb : (p z).b = 0)
    (hi : ∀ s, A.src z s = (p z).base n) :
    ∀ s, (Net.extend p cl x y c d A v es).src z s = (p z).base n := by
  induction es generalizing A v with
  | nil => exact hi
  | cons e es ih =>
    rw [Net.extend]
    apply ih
    rintro (i|i)
    · exact hi i
    · change e.offer p cl n z i.val = _
      simp [Event.offer,Event.output,Event.exterior,Spec.clip,Spec.bottom,
        Spec.ceiling,hb]

theorem trace_flat (x y c d : K) (n J : ℕ) (d₀ : Listing (Aut K))
    (g : Aut K) {u : ℝ} (hu : 5 ≤ u) :
    let A := construct x y c d n J d₀
    ∀ i, A.raw i g u = n * (Trace.cut 192 u).toNat := by
  have h : 0 < u := by linarith
  let z : Samples K := (g,⟨u,h⟩)
  have hb : (allPieces z).b = 0 := by
    change orderAt (1/u) = 0
    exact ite_eq_left (one_div_le_one_div_of_le (by norm_num) hu)
  intro A i
  rw [Net.raw,dite_eq_left h]
  cases i with
  | inl i => rfl
  | inr s =>
    exact flat_incoming (p:=allPieces) (cl:=label) x y c d (beginNet K (Samples K) n)
      (start allPieces n) (schedule d₀ n J J) z hb (fun i => Empty.elim i) s

theorem cut_late {u : ℝ} (h : u ∈ Set.Ico (7:ℝ) 11) :
    (Trace.cut 192 u).toNat = 1 := by
  rcases h with ⟨h₁,h₂⟩
  have hl : (7:ℤ) ≤ ⌊u⌋ := Int.le_floor.mpr (by push_cast; exact h₁)
  have hr : ⌊u⌋ < (11:ℤ) := Int.floor_lt.mpr (by push_cast; exact h₂)
  rw [Trace.cut,ite_eq_left (by constructor <;> linarith),Trace.raw_table]
  split_ifs <;> omega

theorem cut_early {u : ℝ} (h : u ∈ Set.Ico (5:ℝ) 6) :
    (Trace.cut 192 u).toNat = 2 := by
  rcases h with ⟨h₁,h₂⟩
  have hl : (5:ℤ) ≤ ⌊u⌋ := Int.le_floor.mpr (by push_cast; exact h₁)
  have hr : ⌊u⌋ < (6:ℤ) := Int.floor_lt.mpr (by push_cast; exact h₂)
  rw [Trace.cut,ite_eq_left (by constructor <;> linarith),Trace.raw_table]
  split_ifs <;> omega

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms trace_flat
#print axioms cut_late
#print axioms cut_early
