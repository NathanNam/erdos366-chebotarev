import CM11Places
namespace Erdos366.SplitDigits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.BatchGate Erdos366.DigitPrice
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]

/-- The principal product condition of the step. The empty product
works as well, with multiplier one in the application. -/
def Generates (v : PPlace E p) (s : Finset Gal(E/ℚ)) (m : Multiplier E) : Prop :=
  Ideal.span ({m.value} : Set (𝓞 E)) = ∏ g ∈ s, primeAt v g

variable {v : PPlace E p} {s : Finset Gal(E/ℚ)} {m : Multiplier E}

theorem kernel (sp : Split E p) (gen : Generates v s m) (x : 𝓞 E) :
    x ∈ Ideal.span ({m.value} : Set (𝓞 E)) ↔ ∀ g ∈ s, x ∈ primeAt v g := by
  have cp : (s : Set Gal(E/ℚ)).Pairwise (Function.onFun IsCoprime (primeAt v)) := by
    intro g _ k _ hk
    apply Ideal.isCoprime_iff_sup_eq.mpr
    exact (v.val.comap g.toRingHom).isMaximal.coprime_of_ne
      (v.val.comap k.toRingHom).isMaximal ((distinct sp v).ne hk)
  unfold Generates at gen
  rw [gen, Ideal.prod_eq_iInf_of_pairwise_isCoprime cp]
  simp only [Submodule.mem_iInf]

omit [Fact p.Prime] in
theorem size (sp : Split E p) (gen : Generates v s m) :
    Fintype.card (Residue m) = p ^ s.card := by
  rw [← Nat.card_eq_fintype_card]
  change Ideal.absNorm (Ideal.span ({m.value} : Set (𝓞 E))) = _
  unfold Generates at gen
  rw [gen,map_prod]
  refine (Finset.prod_congr rfl (g := fun _ => p) (fun g _ => ?_)).trans
    (Finset.prod_const _)
  let w := v.comap g.toRingHom
  change Ideal.absNorm w.val.asIdeal = p
  rw [w.val.absNorm_eq,(sp w.val w.property).2,pow_one,w.property]

end
end Erdos366.SplitDigits
