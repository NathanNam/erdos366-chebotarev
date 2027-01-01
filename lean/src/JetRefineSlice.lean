import JetFiltration

/-! One slice of a cyclic module. An exact bracket of residual order
both supplies the next annihilator and tests the order in the quotient. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} (F : Fontaine p)

theorem bracket_difference {a b : F.A} (ha : a ∈ F.T) (ha0 : a ≠ 0)
    (hb : b ∈ F.T) (hb0 : b ≠ 0) (hle : ord p (F.θ b) ≤ ord p (F.θ a)) :
    ∃ c ∈ F.T, c ≠ 0 ∧ ord p (F.θ c) = ord p (F.θ a) - ord p (F.θ b) := by
  have va : VExact p.val (F.θ a) (ord p (F.θ a)) := VExact.of_log (mt (F.T_zero_of ha) ha0)
  have vb : VExact p.val (F.θ b) (ord p (F.θ b)) := VExact.of_log (mt (F.T_zero_of hb) hb0)
  let z := F.θ a / F.θ b
  have hz : ‖z‖ ≤ 1 := by
    unfold z
    rw [norm_div,div_le_one (norm_pos_iff.mpr vb.ne),vb]
    exact va.bound.mono hle
  have hs : F.θ (F.br 0 z) = z := by
    have hh := F.br_spec 0 hz
    rw [F.atShift_T _ (F.br_mem ..),pow_zero,pow_one] at hh
    exact hh
  refine ⟨F.br 0 z,F.br_mem ..,fun h => (va.div vb).ne ?_,?_⟩
  · change z = 0
    rw [← hs,h,map_zero]
  · rw [hs]
    exact (va.div vb).log_eq

theorem refine_last (M : Type) [AddCommGroup M] [Module F.A M] (g : M) {r : ℝ}
    (hgen : ∀ x : M, ∃ a ∈ F.T, a • g = x)
    (hkill : ∀ a ∈ F.T, a ≠ 0 → (a • g = 0 ↔ r ≤ ord p (F.θ a)))
    (hatt : ∃ a ∈ F.T, a ≠ 0 ∧ ord p (F.θ a) = r)
    (hp : (p.val : F.A) • g = 0) : Refined F M r := by
  have hp' (x : M) : (p.val : F.A) • x = 0 := by
    obtain ⟨a,_,rfl⟩ := hgen x
    rw [smul_comm,hp,smul_zero]
  rw [← zero_add r]
  exact .step (⊥ : Submodule F.A M).subtype LinearMap.id Subtype.val_injective
    (by simp) Function.surjective_id (.zero _) hp' g hgen hkill hatt

theorem refine_slice (M : Type) [AddCommGroup M] [Module F.A M] (g : M) {r : ℝ}
    (hgen : ∀ x : M, ∃ a ∈ F.T, a • g = x)
    (hkill : ∀ a ∈ F.T, a ≠ 0 → (a • g = 0 ↔ r ≤ ord p (F.θ a)))
    (b : F.A) (hb : b ∈ F.T) (hb0 : b ≠ 0) (hp : (p.val : F.A) • g = b • g)
    (U : Submodule F.A M) (hU : ∀ x, x ∈ U ↔ ∃ a : F.A, a • (b • g) = x)
    (hc : ∃ c ∈ F.T, c ≠ 0 ∧ ord p (F.θ c) = r - ord p (F.θ b))
    (hu : Refined F U (r - ord p (F.θ b))) : Refined F M r := by
  have gen (x : M ⧸ U) : ∃ a ∈ F.T, a • U.mkQ g = x := by
    obtain ⟨y,rfl⟩ := U.mkQ_surjective x
    obtain ⟨a,ha,rfl⟩ := hgen y
    exact ⟨a,ha,(map_smul ..).symm⟩
  have hp' (x : M ⧸ U) : (p.val : F.A) • x = 0 := by
    obtain ⟨a,_,rfl⟩ := gen x
    rw [smul_comm,← map_smul,hp]
    have hz : U.mkQ (b • g) = 0 :=
      (Submodule.Quotient.mk_eq_zero U).mpr ((hU _).mpr ⟨1,one_smul ..⟩)
    rw [hz,smul_zero]
  have kill (a : F.A) (ha : a ∈ F.T) (ha0 : a ≠ 0) :
      a • U.mkQ g = 0 ↔ ord p (F.θ b) ≤ ord p (F.θ a) := by
    rw [← map_smul]
    change Submodule.Quotient.mk (a • g) = (0 : M ⧸ U) ↔ _
    rw [Submodule.Quotient.mk_eq_zero,hU]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨c,hc,hc0,hv⟩ := hc
      have hbg : (c*b) • g = 0 := by
        rw [hkill _ (F.T.mul_mem hc hb) (mul_ne_zero hc0 hb0),val_mul F hc hb hc0 hb0,hv]
        linarith
      have hag : (c*a) • g = 0 := by
        rw [mul_smul,← hx,smul_comm c x,← mul_smul c b,hbg,smul_zero]
      rw [hkill _ (F.T.mul_mem hc ha) (mul_ne_zero hc0 ha0),val_mul F hc ha hc0 ha0,hv] at hag
      linarith
    · intro hle
      have va : VExact p.val (F.θ a) (ord p (F.θ a)) := VExact.of_log (mt (F.T_zero_of ha) ha0)
      have vb : VExact p.val (F.θ b) (ord p (F.θ b)) := VExact.of_log (mt (F.T_zero_of hb) hb0)
      obtain ⟨x,hx⟩ := F.T_dvd hb ha (by rw [vb]; exact va.bound.mono hle)
      exact ⟨x,by rw [hx,mul_smul,smul_comm]⟩
  rw [← sub_add_cancel r (ord p (F.θ b))]
  exact .step U.subtype U.mkQ Subtype.val_injective (by simp) U.mkQ_surjective
    hu hp' (U.mkQ g) gen kill ⟨b,hb,hb0,rfl⟩

end
end Global366.Jet
#print axioms Global366.Jet.bracket_difference
#print axioms Global366.Jet.refine_last
#print axioms Global366.Jet.refine_slice
