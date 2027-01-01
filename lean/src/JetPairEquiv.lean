import JetFilteredPair
import Mathlib.LinearAlgebra.Isomorphisms

/-! Any p-killed cyclic factor described by a bracket generator and
threshold is the concrete quotient by p and a threshold bracket. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : Nat.Primes} (F : Fontaine p)


variable (P : Type) [AddCommGroup P] [Module F.A P] (u : P)

theorem pair_kernel {r : ℝ} (hp : ∀ x : P, (p.val : F.A) • x = 0)
    (hkill : ∀ a ∈ F.T, a ≠ 0 → (a • u = 0 ↔ r ≤ ord p (F.θ a)))
    {t : F.A} (ht : t ∈ F.T) (hn : t ≠ 0) (he : ord p (F.θ t) = r) :
    pairIdeal F t = LinearMap.ker (LinearMap.toSpanSingleton F.A P u) := by
  have hsub : pairIdeal F t ≤ LinearMap.ker (LinearMap.toSpanSingleton F.A P u) := by
    intro z hz
    obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp hz
    change (a * (p.val : F.A) + b*t) • u = 0
    rw [add_smul,mul_smul,mul_smul,hp,(hkill _ ht hn).mpr he.ge,smul_zero,smul_zero,zero_add]
  refine le_antisymm hsub ?_
  intro x hx
  obtain ⟨a,ha,hxa⟩ := pair_reduce F ht hn x
  have hag : a • u = 0 := by
    have hd : (x-a) • u = 0 := hsub hxa
    change x • u = 0 at hx
    rw [sub_smul,hx,zero_sub,neg_eq_zero] at hd
    exact hd
  have hai : a ∈ pairIdeal F t := by
    by_cases h : a = 0
    · exact h.symm ▸ (pairIdeal F t).zero_mem
    have hk := (pair_criterion F ht hn ha h).mpr (he.trans_le ((hkill a ha h).mp hag))
    rw [← map_smul,smul_eq_mul,mul_one] at hk
    exact (Submodule.Quotient.mk_eq_zero _).mp hk
  simpa only [sub_add_cancel] using (pairIdeal F t).add_mem hxa hai

theorem pair_equiv {r : ℝ} (hp : ∀ x : P, (p.val : F.A) • x = 0)
    (hgen : ∀ x : P, ∃ a ∈ F.T, a • u = x)
    (hkill : ∀ a ∈ F.T, a ≠ 0 → (a • u = 0 ↔ r ≤ ord p (F.θ a)))
    {t : F.A} (ht : t ∈ F.T) (hn : t ≠ 0) (he : ord p (F.θ t) = r) :
    ∃ e : pairMod F t ≃ₗ[F.A] P, ∀ x, e ((pairIdeal F t).mkQ x) = x • u := by
  let f := LinearMap.toSpanSingleton F.A P u
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨a,_,h⟩ := hgen x
    exact ⟨a,h⟩
  have hk : pairIdeal F t = LinearMap.ker f := pair_kernel F P u hp hkill ht hn he
  refine ⟨(Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hf),?_⟩
  intro x
  change f.quotKerEquivOfSurjective hf
    (Submodule.quotEquivOfEq _ _ hk (Submodule.Quotient.mk x)) = _
  rw [Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

end
end Global366.Jet


#print axioms Global366.Jet.pair_kernel
#check Global366.Jet.pair_equiv
#print axioms Global366.Jet.pair_equiv
