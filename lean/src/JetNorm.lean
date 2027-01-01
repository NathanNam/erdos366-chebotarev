import JetTable

/-! An attained normalized pivot determines a closed ball in the first
truncation. Its unnormalized order includes the denominator valuation. -/
namespace Global366.Jet.Table
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes} {F : Fontaine p} {S ι : Type} [CommRing S] {m : ℕ}
variable (B : Table F S ι m) [DecidableEq ι]

theorem norm_pivot (k : ι → ℕ) (i : ι)
    (h : IsLeast (B.values k i) (sInf (B.values k i))) :
    ∃ z : ℂ_[p], z ≠ 0 ∧ ‖z‖ ≤ 1 ∧
      ord p z = sInf (B.values k i) + ord p ((B.pt i).θ (B.den i)) ∧
      ∀ a : S, Jet.mk (B.pt i).ξ 1 a ∈ LinearMap.range (B.pivotMap k i) ↔
        ‖(B.pt i).θ a‖ ≤ ‖z‖ := by
  obtain ⟨u,hu,hne,hord⟩ := h.1
  let b := Change.divide (B.pt i) (k i) (Change.dot (B.row i) u)
  let z := B.read k i u * (B.pt i).θ (B.den i)
  have hb : (B.pt i).θ b = z := by
    dsimp only [z,read,Change.output]
    rw [div_mul_cancel₀ _ (B.hn i)]
  have hz : z ≠ 0 := mul_ne_zero hne (B.hn i)
  have huval : VExact p.val (B.read k i u) (sInf (B.values k i)) :=
    hord ▸ (show VExact p.val (B.read k i u) (ord p (B.read k i u)) from VExact.of_log hne)
  have hzval : VExact p.val z (sInf (B.values k i) + ord p ((B.pt i).θ (B.den i))) :=
    huval.mul (VExact.of_log (B.hn i))
  refine ⟨z,hz,hb ▸ (B.pt i).small b,hzval.log_eq,?_⟩
  intro a
  constructor
  · intro ha
    obtain ⟨v,hv,he⟩ := (B.mem_pivot k i a).mp ha
    rw [he]
    by_cases hvn : B.read k i v = 0
    · rw [hvn,zero_mul,norm_zero]
      exact norm_nonneg _
    have hvval : VExact p.val (B.read k i v) (ord p (B.read k i v)) := VExact.of_log hvn
    have hle := h.2 (show ord p (B.read k i v) ∈ B.values k i from ⟨v,hv,hvn,rfl⟩)
    have hbound : ‖B.read k i v‖ ≤ ‖B.read k i u‖ :=
      (hvval.bound_iff.mpr hle).trans_eq (show ‖B.read k i u‖ =
        (p.val : ℝ) ^ (-sInf (B.values k i)) from huval).symm
    dsimp only [z]
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
  · intro ha
    obtain ⟨c,hc⟩ := (B.pt i).lift ((B.pt i).θ a / z)
      (by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hz)).mpr ha)
    have hm : Jet.mk (B.pt i).ξ 1 b ∈ LinearMap.range (B.pivotMap k i) :=
      (B.mem_pivot k i b).mpr ⟨u,hu,hb⟩
    have he : Jet.mk (B.pt i).ξ 1 (c • b) = Jet.mk (B.pt i).ξ 1 a := by
      rw [mk_eq_iff,smul_eq_mul,map_mul,hc,hb,div_mul_cancel₀ _ hz]
    rw [← he,map_smul]
    exact (LinearMap.range (B.pivotMap k i)).smul_mem c hm

end
end Global366.Jet.Table

#check Global366.Jet.Table.norm_pivot
#print axioms Global366.Jet.Table.norm_pivot
