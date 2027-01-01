import SK139DepthReverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith
open Erdos366.Skeleton.Depths Erdos366.BatchGate Erdos366.RingGate
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8400

variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

open Finset

abbrev rf186 (v : FinPlace E) := IsLocalRing.ResidueField (IntegersAt v)

def grid186 (v : FinPlace E) (x : Fin N → ℕ) : Fin N → rf186 v := fun i => (x i : rf186 v)

theorem zeroChar186 (v : FinPlace E) (k : ℕ) :
    (k : rf186 v) = 0 ↔ v.resPrime.val ∣ k := by
  rw [← map_natCast (residueMap v), ← RingHom.mem_ker, Erdos366.BatchGate.kernel,
    v.natCast_mem]

theorem castSmall186 (v : FinPlace E) {k l : ℕ}
    (hk : k < v.resPrime.val) (hl : l < v.resPrime.val)
    (he : (k : rf186 v) = (l : rf186 v)) : k = l := by
  rcases lt_trichotomy k l with h | h | h
  · have hd : v.resPrime.val ∣ l-k := by
      rw [← zeroChar186, Nat.cast_sub h.le, he, sub_self]
    exact (hl.not_ge ((Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd).trans (Nat.sub_le _ _))).elim
  · exact h
  · have hd : v.resPrime.val ∣ k-l := by
      rw [← zeroChar186, Nat.cast_sub h.le, he, sub_self]
    exact (hk.not_ge ((Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd).trans (Nat.sub_le _ _))).elim

/-- A proper subspace omits at least one coordinate vector. -/
theorem outside186 (v : FinPlace E) (W : Submodule (rf186 v) (Fin N → rf186 v))
    (hw : W ≠ ⊤) :
    ∃ y : Fin N → ℕ, (∀ j, y j ≤ 1) ∧ grid186 v y ∉ W := by
  by_contra! h
  apply hw
  apply eq_top_iff.mpr
  intro x _
  let y (i : Fin N) (j : Fin N) : ℕ := if i = j then 1 else 0
  have he : (∑ i, x i • grid186 v (y i)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,grid186,y]
  rw [← he]
  exact Submodule.sum_mem _ fun i _ => W.smul_mem _ (h (y i) (fun j => by
    unfold y
    split <;> simp))

/-- Each proper space forbids at most one parameter along this line. -/
theorem uniqueBad186 {K : Type} [Field K] (W : Submodule K (Fin N → K))
    {x y : Fin N → K} (hxy : x ∉ W ∨ y ∉ W) {a b : K}
    (ha : x + a • y ∈ W) (hb : x + b • y ∈ W) : a = b := by
  by_contra h
  have h₀ : (a - b) • y ∈ W := by
    rw [sub_smul]
    simpa using W.sub_mem ha hb
  have hy : y ∈ W := (W.smul_mem_iff (sub_ne_zero.mpr h)).mp h₀
  have hx : x ∈ W := by simpa using W.sub_mem ha (W.smul_mem a hy)
  exact hxy.elim (fun h => h hx) fun h => h hy

theorem stepGrid186 (v : FinPlace E) (x y : Fin N → ℕ) (t : ℕ) :
    grid186 v (fun j => x j + t * y j) =
      grid186 v x + (t : rf186 v) • grid186 v y := by
  funext i
  simp [grid186]

variable (W : ∀ v : FinPlace E, Submodule (rf186 v) (Fin N → rf186 v))

theorem chooseStep186 (s : Finset (FinPlace E)) (L : ℕ) (hs : s.card ≤ L)
    (hp : ∀ v ∈ s, L < v.resPrime.val) (x y : Fin N → ℕ)
    (h : ∀ v ∈ s, W v ≠ ⊤ → grid186 v x ∉ W v ∨ grid186 v y ∉ W v) :
    ∃ t ≤ L, ∀ v ∈ s, W v ≠ ⊤ → grid186 v (fun j => x j + t * y j) ∉ W v := by
  let bad (v : FinPlace E) := (range (L+1)).filter fun t =>
    W v ≠ ⊤ ∧ grid186 v (fun j => x j + t * y j) ∈ W v
  have hc (v : FinPlace E) (hv : v ∈ s) : (bad v).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,hne,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,_,hb'⟩ := mem_filter.mp hb
    rw [stepGrid186] at ha' hb'
    exact castSmall186 v ((Nat.le_of_lt_succ (mem_range.mp ha)).trans_lt (hp v hv))
      ((Nat.le_of_lt_succ (mem_range.mp hb)).trans_lt (hp v hv))
      (uniqueBad186 (W v) (h v hv hne) ha' hb')
  have hlt : (s.biUnion bad).card < (range (L+1)).card := by
    refine lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum hc)) ?_
    simpa using Nat.lt_succ_of_le hs
  obtain ⟨t,ht,hout⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨t,Nat.le_of_lt_succ (mem_range.mp ht),fun v hv hne hmem => ?_⟩
  exact hout (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨ht,hne,hmem⟩⟩)

/-- A simultaneous integer grid for arbitrary varying residue fields.
At most one small coordinate step is required per place. -/
theorem avoid186 (s : Finset (FinPlace E)) (L : ℕ) (hs : s.card ≤ L)
    (hp : ∀ v ∈ s, L < v.resPrime.val) :
    ∃ x : Fin N → ℕ, (∀ i, x i ≤ s.card * L) ∧
      ∀ v ∈ s, W v ≠ ⊤ → grid186 v x ∉ W v := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun _ => Nat.zero_le _,by simp⟩
  | @insert v s hvs ih =>
    have hs' : s.card ≤ L := (card_le_card (subset_insert v s)).trans hs
    obtain ⟨x,hx,hw⟩ := ih hs' (fun w h => hp w (mem_insert_of_mem h))
    by_cases hv : W v = ⊤
    · refine ⟨x,fun j => (hx j).trans (Nat.mul_le_mul_right _
        (card_le_card (subset_insert v s))),?_⟩
      intro w h hn
      rcases mem_insert.mp h with rfl | h
      · exact (hn hv).elim
      · exact hw w h hn
    obtain ⟨y,hy,hn⟩ := outside186 v (W v) hv
    obtain ⟨t,ht,hgood⟩ := chooseStep186 W (insert v s) L hs hp x y (by
      intro w h hw'
      rcases mem_insert.mp h with rfl | h
      · exact Or.inr hn
      · exact Or.inl (hw w h hw'))
    refine ⟨_,fun j => ?_,hgood⟩
    rw [card_insert_of_notMem hvs, Nat.add_mul, one_mul]
    exact Nat.add_le_add (hx j) ((Nat.mul_le_mul_left _ (hy j)).trans (by simpa using ht))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rf186
#print axioms Erdos366.Skeleton.Neutral.grid186
#print axioms Erdos366.Skeleton.Neutral.zeroChar186
#print axioms Erdos366.Skeleton.Neutral.castSmall186
#print axioms Erdos366.Skeleton.Neutral.outside186
#print axioms Erdos366.Skeleton.Neutral.uniqueBad186
#print axioms Erdos366.Skeleton.Neutral.stepGrid186
#print axioms Erdos366.Skeleton.Neutral.chooseStep186
#print axioms Erdos366.Skeleton.Neutral.avoid186
