import FlagEnd

/-! Express the existing reference price using exactly the cuts of the
original packet orders. Extra scalar levels have zero symmetric price. -/
namespace Global366.SlotEnergy.Component.Inputs
open Finset GainLink GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K P S L : Type} [Field K] [NumberField K] [Fintype P] [Fintype S] [Fintype L]
  {n : ℕ} {x y : K}
variable (D : Inputs x y P S L n)

def maxOrder (g : Aut K) (u : ℝ) : ℕ :=
  univ.sup (fun j => counts D.marked j g u)

def colPrice (_D : Inputs x y P S L n) (g : Aut K) (τ : K →ₐ[ℚ] ℂ) : Coord n S → ℝ :=
  Sum.elim (fun i => gs n (archLog (g.symm x) (g.symm y) τ) i.val) (fun _ => 0)

def atPrice (g : Aut K) (u : ℝ) (k : ℕ) (τ : K →ₐ[ℚ] ℂ) : ℝ :=
  ∑ i : Fin (n+1), if k ≤ finalOrders D.scalar n g u (.inl i)
    then gs n (archLog (g.symm x) (g.symm y) τ) i.val else 0

theorem atPrice_eq (g : Aut K) (u : ℝ) (k : ℕ) (τ : K →ₐ[ℚ] ℂ) :
    D.atPrice g u k τ = ∑ i : {i // k ≤ finalOrders D.scalar n g u i}, D.colPrice g τ i.val := by
  rw [← Finset.sum_subtype (univ.filter (fun i => k ≤ finalOrders D.scalar n g u i))
    (by simp) (D.colPrice g τ),sum_filter,Fintype.sum_sum_type]
  simp [atPrice,colPrice]

def cutPrice (g : Aut K) (u : ℝ) (k : ℕ) : ℝ :=
  (∑ τ : K →ₐ[ℚ] ℂ, D.atPrice g u k τ) / (Module.finrank ℚ K : ℝ)

theorem cutPrice_eq (g : Aut K) (u : ℝ) (k : ℕ) :
    D.cutPrice g u k =
      (∑ τ : K →ₐ[ℚ] ℂ, D.atPrice g u k τ) / (Module.finrank ℚ K : ℝ) := rfl

theorem order_le_max (g : Aut K) (u : ℝ) (hu : 0 < u) (i : Coord n S) :
    finalOrders D.scalar n g u i ≤ D.maxOrder g u := by
  rcases Nat.eq_zero_or_pos (finalOrders D.scalar n g u i) with h|h
  · rw [h]
    exact Nat.zero_le _
  let j := D.pair g u hu _ h ⟨i, le_rfl⟩
  exact j.property.trans (le_sup (f:=fun j => counts D.marked j g u) (mem_univ j.val))

private theorem cut_sum (a b : ℕ) (h : a ≤ b) (v : ℝ) :
    (∑ k ∈ range b, if k+1 ≤ a then v else 0) = a * v := by
  have H : (range b).filter (fun k => k+1 ≤ a) = range a := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,H,sum_const,card_range,nsmul_eq_mul]

theorem price_sum (he : Even n) (g : Aut K) (u : ℝ) (hu : 0 < u) (τ : K →ₐ[ℚ] ℂ) :
    levelsLog n (orderAt (1/u)) (Trace.cut 192 u).toNat (archLog (g.symm x) (g.symm y) τ) =
      ∑ k ∈ range (D.maxOrder g u), D.atPrice g u (k+1) τ := by
  have ha : orderAt (1/u) ≤ 2 := by unfold orderAt; split_ifs <;> decide
  have ht := Trace.cut_bounds 192 u
  have hm := Trace.order_le_twice (by norm_num : (5:ℝ) ≤ 192) hu
  have ht' : (Trace.cut 192 u).toNat ≤ 2 := by omega
  have hm' : orderAt (1/u) ≤ 2*(Trace.cut 192 u).toNat := by omega
  let f (i k : ℕ) := if k+1 ≤ Orders.order n (orderAt (1/u)) (Trace.cut 192 u).toNat i
    then gs n (archLog (g.symm x) (g.symm y) τ) i else 0
  change (∑ k ∈ range (3*n), ∑ i ∈ range (n+1), f i k) =
    ∑ k ∈ range (D.maxOrder g u), ∑ i : Fin (n+1), f i.val k
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ k ∈ range (3*n), f i k) (n+1)]
  refine sum_congr rfl fun i _ => ?_
  have h1 := order_bound he ha ht' hm' (Nat.lt_succ_iff.mp i.isLt)
  have h2 : Orders.order n (orderAt (1/u)) (Trace.cut 192 u).toNat i.val ≤ D.maxOrder g u :=
    D.order_le_max g u hu (.inl i)
  unfold f
  rw [cut_sum _ _ h1,cut_sum _ _ h2]

theorem piece_cuts (he : Even n) (g : Aut K) (u : ℝ) (hu : 0 < u) :
    GainLink.piece x y n g u =
      ∑ k ∈ range (D.maxOrder g u), D.cutPrice g u (k+1) := by
  unfold GainLink.piece archAvg cutPrice
  simp_rw [D.price_sum he g u hu]
  rw [sum_comm,← sum_div]

end
end Global366.SlotEnergy.Component.Inputs
#print axioms Global366.SlotEnergy.Component.Inputs.atPrice_eq
#print axioms Global366.SlotEnergy.Component.Inputs.order_le_max
#print axioms Global366.SlotEnergy.Component.Inputs.price_sum
#print axioms Global366.SlotEnergy.Component.Inputs.cutPrice_eq
#print axioms Global366.SlotEnergy.Component.Inputs.piece_cuts
