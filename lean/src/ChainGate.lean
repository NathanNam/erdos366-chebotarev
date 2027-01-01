import ChainGateAux

/-! A two-line comparison, with any number of untouched coordinates,
has a simultaneous certificate at every cut. -/
namespace Global366.SlotEnergy.Component.Chain
open Matrix TwoLines
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
variable {i j : I}

omit [Fintype I] in
theorem gate_orders (o : I → ℕ) (h : i < j) (r : I) :
    move o i j r = o (gatePerm o i j r) := by
  by_cases t : o j < o i
  · by_cases hi : r = i
    · simp [hi,move,gatePerm,t,min_eq_right t.le]
    by_cases hj : r = j
    · simp [hj,move,gatePerm,t,max_eq_left t.le,h.ne']
    simp [move,gatePerm,t,hi,hj,Equiv.swap_apply_def]
  have hl := le_of_not_gt t
  by_cases hi : r = i
  · simp [hi,move,gatePerm,t,min_eq_left hl]
  by_cases hj : r = j
  · simp [hj,move,gatePerm,t,max_eq_right hl,h.ne']
  simp [move,gatePerm,t,hi,hj]

omit [Fintype I] in
theorem gate_support (K : Type) [Field K] (o : I → ℕ) (h : i < j) (m : Move)
    (r s : I) (hs : o s < move o i j r) :
    gate i j (change K m (o i) (o j)) r s = 0 := by
  by_cases hi : r = i
  · subst r
    rw [move,ite_eq_left rfl,lt_min_iff] at hs
    simp [gate,ne_of_apply_ne o hs.1.ne,ne_of_apply_ne o hs.2.ne]
  by_cases hj : r = j
  · subst r
    rw [move,ite_eq_right h.ne',ite_eq_left rfl] at hs
    by_cases si : s = i
    · subst s
      simpa [gate,h.ne'] using supported K m (o i) (o j) 1 0 hs
    by_cases sj : s = j
    · subst s
      simpa [gate,h.ne'] using supported K m (o i) (o j) 1 1 hs
    simp [gate,h.ne',si,sj]
  simp only [move,ite_eq_right hi,ite_eq_right hj] at hs
  simp [gate,hi,hj,ne_of_apply_ne o hs.ne']

omit [Fintype I] in
theorem gate_upper (K : Type) [Field K] (o : I → ℕ) (h : i < j) (m : Move)
    (r s : I) (hs : s < r) :
    gate i j (change K m (o i) (o j)) r (gatePerm o i j s) = 0 := by
  by_cases si : s = i
  · subst s
    by_cases rj : r = j
    · subst r
      have hz := TwoLines.upper K m (o i) (o j) 1 0 (by decide)
      by_cases t : o j < o i <;> simpa [gate,gatePerm,reorder,t,h.ne'] using hz
    by_cases t : o j < o i <;> simp [gate,gatePerm,t,hs.ne',rj]
  by_cases sj : s = j
  · subst s
    by_cases t : o j < o i <;> simp [gate,gatePerm,t,hs.ne',(h.trans hs).ne']
  have he : gatePerm o i j s = s := by
    by_cases t : o j < o i <;> simp [gatePerm,t,Equiv.swap_apply_def,si,sj]
  simp [he,gate,si,sj,hs.ne']

omit [Fintype I] in
theorem gate_diag (K : Type) [Field K] (o : I → ℕ) (h : i < j) (m : Move) (r : I) :
    (gate i j (change K m (o i) (o j)) r (gatePerm o i j r))^2 = 1 := by
  by_cases hi : r = i
  · subst r
    have hd := TwoLines.diagonal K m (o i) (o j) 0
    by_cases t : o j < o i <;> simpa [gate,gatePerm,reorder,t,h.ne'] using hd
  by_cases hj : r = j
  · subst r
    have hd := TwoLines.diagonal K m (o i) (o j) 1
    by_cases t : o j < o i <;> simpa [gate,gatePerm,reorder,t,h.ne'] using hd
  by_cases t : o j < o i <;> simp [gate,gatePerm,t,hi,hj,Equiv.swap_apply_def]

theorem gate_lead (K : Type) [Field K] (o : I → ℕ) (h : i < j) (m : Move)
    (r s : I) (hs : r ≤ s) :
    (gate i j (change K m (o i) (o j)) * gate i j (old K m)) r s =
      if r = s then 1 else 0 := by
  rw [gate_product h]
  change gate i j (output K m (o i) (o j)) r s = _
  by_cases hi : r = i
  · subst r
    by_cases si : s = i
    · simpa [gate,si] using triangular K m (o i) (o j) 0 0 le_rfl
    by_cases sj : s = j
    · simpa [gate,sj,h.ne,h.ne'] using triangular K m (o i) (o j) 0 1 (by decide)
    simp [gate,si,Ne.symm si,sj]
  by_cases hj : r = j
  · subst r
    have si := (h.trans_le hs).ne'
    by_cases sj : s = j
    · simpa [gate,sj,h.ne'] using triangular K m (o i) (o j) 1 1 le_rfl
    simp [gate,si,h.ne',sj,Ne.symm sj]
  simp [gate,hi,hj]

def stepCert (σ : K →+* ℂ) (o : I → ℕ) (i j : I) (h : i < j) (m : Move) :
    Cert (gate i j (old K m)) o (move o i j) σ where
  e := gatePerm o i j
  C := gate i j (change K m (o i) (o j))
  orders := gate_orders o h
  support := gate_support K o h m
  built k := by
    apply Volume.Built.upper
    · intro r s hs
      exact (congrArg σ (gate_upper K o h m r.val s.val hs)).trans (map_zero σ)
    intro r
    let z := gate i j (change K m (o i) (o j)) r.val (gatePerm o i j r.val)
    change ‖σ z‖ = 1
    have hd : z^2 = 1 := gate_diag K o h m r.val
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hd.trans (one_pow 2).symm) with he|he <;> simp [he]
  lead := gate_lead K o h m

end
end Global366.SlotEnergy.Component.Chain
#print axioms Global366.SlotEnergy.Component.Chain.stepCert
