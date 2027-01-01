import OrientDiagonal

/-! Equal-shift contact is the operator norm of the difference of two integral embeddings. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} {N : ℕ} {i j : Fin N}

omit [IsGalois ℚ K] in
theorem diff_le_eta (P : Prism p K) (s : ℕ) (a b : Fontaine.Branch p K) (x : 𝓞 K) :
    ‖a x - b x‖ ≤ ‖P.ev (s,a) (P.eta (s,b))‖ := by
  have hb : ‖b x‖ ≤ 1 := by
    simpa only [P.ev_of] using P.norm_ev_le_one (s,b) (P.of x)
  let y := P.of x - P.teich s (b x)
  have ev (c : Fontaine.Branch p K) : P.ev (s,c) y = c x - b x := by
    unfold y
    rw [map_sub,P.ev_of,P.ev_teich _ _ _ hb]
  have hz : P.ev (s,b) y = 0 := (ev b).trans (sub_self _)
  obtain ⟨r,hr⟩ := (P.ker _ _).mp hz
  rw [← ev a,hr,map_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (P.norm_ev_le_one _ _)

theorem eval_difference (F : Fontaine p) (s : ℕ) (a b : Fontaine.Branch p K) {r : ℝ}
    (hr : 0 ≤ r) (hb : ∀ x : 𝓞 K, ‖a x - b x‖ ≤ r) (y : (Change.actual F K).R) :
    ‖(Change.actual F K).ev (s,a) y - (Change.actual F K).ev (s,b) y‖ ≤ r := by
  obtain ⟨c,rfl⟩ := actual_cover F K y
  rw [map_sum,map_sum,← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr
  intro l _
  rw [map_mul,map_mul,actual_ev,actual_ev,Prism.ev_of,Prism.ev_of,← sub_mul,norm_mul]
  have hc : ‖F.atShift s (c l)‖ ≤ 1 := by
    rw [← actual_ev F K s a]
    exact Prism.norm_ev_le_one _ _ _
  exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans (hb _)

theorem diagonal_iff (F : Fontaine p) (s : ℕ) (a b : Fontaine.Branch p K) {r : ℝ}
    (hr : 0 ≤ r) :
    let P := Change.actual F K
    ‖P.ev (s,a) (P.eta (s,b))‖ ≤ r ↔ ∀ x : 𝓞 K, ‖a x - b x‖ ≤ r := by
  intro P
  refine ⟨fun h x => (diff_le_eta P s a b x).trans h, fun hb => ?_⟩
  simpa only [P,Prism.ev_eta_self,sub_zero] using eval_difference F s a b hr hb (P.eta (s,b))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms diff_le_eta
#print axioms eval_difference
#print axioms diagonal_iff
