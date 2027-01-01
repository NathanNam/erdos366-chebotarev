import OrientRect

/-! A simultaneous unit at the higher shift is a unit at every lower evaluation. A single positive-contact partner suffices at each branch. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} {N : ℕ} {i j : Fin N}

theorem lower_unit (v : PPlace K p.val) (hij : i < j) (g : Aut K)
    (c : (Change.actual (prism p) K).R)
    (hh : ∀ h : Aut K, ‖(Change.actual (prism p) K).ev (j.val,atBranch v h) c‖ = 1) :
    ‖(Change.actual (prism p) K).ev (i.val,atBranch v g) c‖ = 1 := by
  let P := Change.actual (prism p) K
  let s := (i.val,atBranch v g)
  obtain ⟨h,hpos⟩ := positive_partner v hij g
  let t := (j.val,atBranch v h)
  have hsmall : ‖P.ev t (P.eta s)‖ < 1 := by
    by_contra! hn
    have he := le_antisymm (P.norm_ev_le_one _ _) hn
    have hz : fullKernel v j i h g = 0 := by
      unfold fullKernel fullRaw
      rw [ite_eq_right (fun he' => hij.ne' he'.1),ord,he,Real.log_one,neg_zero,zero_div]
    have hrec := kernel_reciprocal v i j g h
    rw [hz,mul_zero] at hrec
    have hp : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
    exact (mul_pos (by positivity) hpos).ne hrec.symm
  apply le_antisymm (P.norm_ev_le_one _ _)
  by_contra! hc
  let y := P.teich i.val (P.ev s c)
  have hs : P.ev s y = P.ev s c :=
    P.ev_teich i.val (atBranch v g) _ (P.norm_ev_le_one s _)
  have hz : P.ev s (c - y) = 0 := by rw [map_sub,hs,sub_self]
  obtain ⟨b,hb⟩ := (P.ker _ _).mp hz
  have ht : P.ev t y = P.ev s c ^ (p.val ^ (j.val-i.val)) := by
    have he := P.teich_consistent (show P.isTeich y from P.isTeich_teich _ _)
      i.val (j.val-i.val) (atBranch v g) (atBranch v h)
    rw [Nat.add_sub_of_le (show i.val ≤ j.val from hij.le)] at he
    exact he.trans (congrArg (· ^ (p.val ^ (j.val-i.val))) hs)
  have hy : ‖P.ev t y‖ < 1 := by
    rw [ht,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hc (pow_ne_zero _ p.prop.ne_zero)
  have ha : ‖P.ev t (c - y)‖ < 1 := by
    rw [hb,map_mul,norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (P.norm_ev_le_one _ _)) hsmall
  have hc' : ‖P.ev t c‖ < 1 := by
    have he := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hy)
    rwa [← map_add,sub_add_cancel] at he
  exact hc'.ne (hh h)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms lower_unit
