import JetSizedCyclic
import JetRestrict

/-! Comparison with any finite filtration by cyclic factors killed by p.
Each factor is given by a generator and its exact bracket annihilator.
This proof neither assumes additivity of a valuation length nor infers
the existence of a filtration from it. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : Nat.Primes} (F : Fontaine p)


inductive Refined : (M : Type) → [AddCommGroup M] → [Module F.A M] → ℝ → Prop where
  | zero (M : Type) [AddCommGroup M] [Module F.A M] [Subsingleton M] :
      Refined M 0
  | step {M N P : Type} [AddCommGroup M] [Module F.A M] [AddCommGroup N] [Module F.A N]
      [AddCommGroup P] [Module F.A P] {c r : ℝ}
      (f : M →ₗ[F.A] N) (g : N →ₗ[F.A] P)
      (hf : Function.Injective f) (hfg : LinearMap.range f = LinearMap.ker g)
      (hg : Function.Surjective g) (h : Refined M c)
      (hp : ∀ x : P, (p.val : F.A) • x = 0)
      (u : P) (hgen : ∀ x : P, ∃ a ∈ F.T, a • u = x)
      (hkill : ∀ a ∈ F.T, a ≠ 0 → (a • u = 0 ↔ r ≤ ord p (F.θ a)))
      (hatt : ∃ a ∈ F.T, a ≠ 0 ∧ ord p (F.θ a) = r) :
      Refined N (c + r)

variable {M : Type} [AddCommGroup M] [Module F.A M] {r v : ℝ}

theorem refined_sized (h : Refined F M r) : Sized F M r := by
  induction h with
  | zero N => exact sized_zero F N
  | step f g hf hfg hg _ _ u hgen hkill hatt ih =>
    exact sized_exact F f g hf hfg hg ih (sized_cyclic F _ u hgen hkill hatt)

theorem refined_agree (h : Refined F M r) (hv : Sized F M v) : r = v :=
  (Sized.eq_length F (refined_sized F h)).symm.trans (Sized.eq_length F hv)

theorem refined_unique (h : Refined F M r) (h' : Refined F M v) : r = v :=
  refined_agree F h (refined_sized F h')

/-- Multiplying one exact annihilator per factor gives an annihilator
at the total valuation. This need not be the least annihilator of M. -/
theorem refined_witness (h : Refined F M r) :
    ∃ a ∈ F.T, a ≠ 0 ∧ ord p (F.θ a) = r ∧ ∀ x : M, a • x = 0 := by
  induction h with
  | zero N =>
    exact ⟨1,F.T.one_mem,one_ne_zero,by simp [ord],fun _ => Subsingleton.elim _ _⟩
  | step f g hf hfg hg _ _ u hgen hkill hatt ih =>
    obtain ⟨a,ha,han,hae,hax⟩ := ih
    obtain ⟨b,hb,hbn,hbe⟩ := hatt
    refine ⟨a*b,F.T.mul_mem ha hb,mul_ne_zero han hbn,?_,?_⟩
    · rw [val_mul F ha hb han hbn,hae,hbe]
    intro x
    have he : b • x ∈ LinearMap.range f := by
      rw [hfg,LinearMap.mem_ker,map_smul]
      obtain ⟨d,_,hd⟩ := hgen (g x)
      rw [← hd,smul_comm,(hkill b hb hbn).mpr hbe.ge,smul_zero]
    obtain ⟨y,hy⟩ := he
    rw [mul_smul,← hy,← map_smul,hax,map_zero]

/-- The annihilation bound of the truncated Witt length lemma. -/
theorem refined_kill (h : Refined F M r) {t : F.A} (ht : t ∈ F.T)
    (hle : r ≤ ord p (F.θ t)) (x : M) : t • x = 0 := by
  by_cases ht0 : t = 0
  · rw [ht0,zero_smul]
  obtain ⟨a,ha,han,hae,hax⟩ := refined_witness F h
  have ha' : VExact p.val (F.θ a) r := hae ▸ VExact.of_log (p:=p.val) (mt (F.T_zero_of ha) han)
  have ht' : VExact p.val (F.θ t) (ord p (F.θ t)) := VExact.of_log (mt (F.T_zero_of ht) ht0)
  obtain ⟨u,hu⟩ := F.T_dvd ha ht (by rw [ha']; exact ht'.bound.mono hle)
  rw [hu,mul_comm,mul_smul,hax,smul_zero]

end
end Global366.Jet


#check Global366.Jet.Refined.step
#print axioms Global366.Jet.refined_sized
#print axioms Global366.Jet.refined_agree
#print axioms Global366.Jet.refined_unique
#print axioms Global366.Jet.refined_witness
#print axioms Global366.Jet.refined_kill
