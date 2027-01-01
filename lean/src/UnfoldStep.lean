import UnfoldLabelDef

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

def samples (x : Prof K) (w : ℝ) (a : ℕ) := T.sample x a w

def atEnds (M : ℕ) (p : Nat.Primes) (δ : ℝ) (r : ℕ)
    (x y X Y : ℕ → ℝ) : ℝ :=
  if r = 0 then
    let c := avg M (fun a => x a * Y a)
    δ*c - if p.val = M then c - avg M x * avg M Y else 0
  else along M p r x Y + along M p r y X

theorem kernel_ends (M : ℕ) (p : Nat.Primes) (δ : ℝ) (r : ℕ)
    (x y : ℝ → ℕ → ℝ) (w : ℝ) :
    kernel M p δ x y r w =
      atEnds M p δ r (x w) (y w) (x ((p.val:ℝ)^r*w)) (y ((p.val:ℝ)^r*w)) := by
  by_cases h : r = 0 <;> simp [kernel, atEnds, h]

theorem ends_off (M : ℕ) (p : Nat.Primes) (δ : ℝ) (r : ℕ) (x y X Y : ℕ → ℝ)
    (h : (x = 0 ∧ y = 0) ∨ (X = 0 ∧ Y = 0)) :
    atEnds M p δ r x y X Y = 0 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [atEnds,along,avg]

omit [IsGalois ℚ K] in
theorem samples_off (hx : D.Step x) {w : ℝ} (hw : 0 < w)
    (h : w ∉ Set.Ico (D.z 0) (D.z D.N)) : samples T x w = 0 := by
  funext a
  simp [samples,Slots.sample,hx.off_grid _ w hw h]

omit [IsGalois ℚ K] in
theorem kernel_off (p : Nat.Primes) (δ : ℝ) (r : ℕ) (hx : D.Step x) (hy : D.Step y)
    {w : ℝ} (hw : 0 < w) (h : w ∉ Set.Ico (D.z 0) (D.z D.N / (p.val:ℝ)^r)) :
    kernel M p δ (samples T x) (samples T y) r w = 0 := by
  rw [kernel_ends]
  apply ends_off
  have hp := zero_lt_one.trans (Read366.pgt p)
  by_cases ha : D.z 0 ≤ w
  · have hb : D.z D.N ≤ w * (p.val:ℝ)^r :=
      (div_le_iff₀ (by positivity)).mp (le_of_not_gt (fun ht => h ⟨ha,ht⟩))
    have he : (p.val:ℝ)^r*w ∉ Set.Ico (D.z 0) (D.z D.N) :=
      fun ht => hb.not_gt ((mul_comm _ _).trans_lt ht.2)
    exact .inr ⟨samples_off T hx (by positivity) he,samples_off T hy (by positivity) he⟩
  · have he : w ∉ Set.Ico (D.z 0) (D.z D.N) := fun ht => ha ht.1
    exact .inl ⟨samples_off T hx hw he, samples_off T hy hw he⟩

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.kernel_ends
#print axioms Reflection.ends_off
#print axioms Reflection.samples_off
#print axioms Reflection.kernel_off
