import ChainGate
import ChainCompose

/-! All earlier splits are remembered by their boundaries. An exchange
must stay inside one unseparated interval. This invariant is independent
of the numerical orders, even in the presence of ties or zero orders. -/
namespace Global366.SlotEnergy.Component.Chain
open Matrix TwoLines Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
  {i j r s d : I} {l : List I} {L : Matrix I I K}

def Along (l : List I) (r s : I) : Prop :=
  ∀ d ∈ l, d < r → d < s

def Clean (l : List I) (L : Matrix I I K) : Prop :=
  ∀ r s, Along l r s → L r s = if r = s then 1 else 0

omit [Fintype I] in
theorem along_le (l : List I) (h : r ≤ s) : Along l r s :=
  fun _ _ he => he.trans_le h

omit [Fintype I] in
theorem gate_block (hij : i < j) (h : Along l j i) (A : Matrix (Fin 2) (Fin 2) K)
    (hne : gate i j A r s ≠ 0) (d : I) (hd : d ∈ l) : d < r ↔ d < s := by
  have eq : d < i ↔ d < j := ⟨fun a => a.trans hij, h d hd⟩
  by_cases hr : r = i
  · subst r
    by_cases hs : s = i
    · rw [hs]
    by_cases ht : s = j
    · rwa [ht]
    exact (hne (by simp [gate,hs,ht])).elim
  by_cases ht : r = j
  · subst r
    by_cases hs : s = i
    · rw [hs]; exact eq.symm
    by_cases hu : s = j
    · rw [hu]
    exact (hne (by simp [gate,hr,hs,hu])).elim
  have he : r = s := by
    by_contra hm
    exact hne (by simp [gate,hr,ht,hm])
  rw [he]

theorem sandwich (hij : i < j) (h : Along l j i) (hc : Clean l L)
    (A B : Matrix (Fin 2) (Fin 2) K) (hrs : Along l r s) :
    (gate i j A * L * gate i j B) r s = (gate i j A * gate i j B) r s := by
  conv_rhs => rw [← Matrix.mul_one (gate i j A)]
  simp only [Matrix.mul_apply,Finset.sum_mul]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases hx : gate i j A r x = 0
  · simp only [hx,zero_mul]
  by_cases hy : gate i j B y s = 0
  · simp only [hy,mul_zero]
  have hh : Along l x y := fun d hd he =>
    (gate_block hij h B hy d hd).mpr (hrs d hd ((gate_block hij h A hx d hd).mpr he))
  rw [hc x y hh,Matrix.one_apply]

theorem split_clean (hi : i ≤ d) (hj : d < j)
    (h : Along l j i) (hc : Clean l L) (m : Move) (a b : ℕ) :
    Clean (d::l) (gate i j (change K m a b) * L * gate i j (old K m)) := by
  intro r s hrs
  have hij : i < j := hi.trans_lt hj
  have h0 : Along l r s := fun v hv => hrs v (List.mem_cons_of_mem _ hv)
  rw [sandwich hij h hc _ _ h0,gate_product hij]
  change gate i j (output K m a b) r s = _
  by_cases hr : r = i
  · subst r
    by_cases hs : s = i
    · simpa [gate,hs] using triangular K m a b 0 0 le_rfl
    by_cases ht : s = j
    · simpa [gate,ht,hij.ne,hij.ne'] using triangular K m a b 0 1 (by decide)
    simp [gate,hs,ht,Ne.symm hs]
  by_cases ht : r = j
  · subst r
    have hs : s ≠ i := ne_of_gt (hi.trans_lt (hrs d (by simp) hj))
    by_cases he : s = j
    · simpa [gate,he,hij.ne'] using triangular K m a b 1 1 le_rfl
    simp [gate,hr,hs,he,Ne.symm he]
  simp [gate,hr,ht]

end
end Global366.SlotEnergy.Component.Chain
open Global366.SlotEnergy.Component.Chain
#print axioms sandwich
#print axioms split_clean
