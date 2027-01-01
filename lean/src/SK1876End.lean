import SK1856End
import SK164Equiv
import SK163Balance
import S14Residue
import SK1810End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.BatchGate Erdos366.Skeleton.Prime
open Erdos366.UniformStep (grain)
open Real
open scoped NumberField
set_option maxHeartbeats 2300000

def SplitAt1876 (F : Type) [Field F] [NumberField F]
    (P : Finset ℕ) (p₀ G : ℕ) (u : ℝ) (p : ℕ) : Prop :=
  p.Prime ∧ p ∉ P ∧ p ≠ p₀ ∧ Split F p ∧
  u ≤ log p ∧ log p ≤ u + grain G

def SplitIntervals1876 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F],
    (∀ φ : F →+* ℂ, ¬ ComplexEmbedding.IsReal φ) →
    ∀ (P : Finset ℕ), PrimeSet P → ∀ p₀ : ℕ → ℕ, Auxiliary F P p₀ →
    ∀ a b : ℝ, 0 < a → a ≤ b →
    ∀ᶠ G : ℕ in atTop, ∀ u : ℝ,
      (u ∈ Set.Icc (a * (log G)^8) (b * (log G)^8) ∨
        u ∈ Set.Icc (a * (G : ℝ)^6) (b * (G : ℝ)^6)) →
      ∃ p : ℕ, SplitAt1876 F P (p₀ G) G u p

theorem forget1876 (h : PrincipalIntervals) : SplitIntervals1876 := by
  intro F _ _ _ hi P hp p₀ aux a b ha hab
  filter_upwards [h F hi P hp p₀ aux a b ha hab] with G supply
  intro u hu
  obtain ⟨p,hp,hP,h₀,sp,_,bounds⟩ := supply u hu
  exact ⟨p,hp,hP,h₀,sp,bounds⟩

theorem residue1876 (v : FinPlace E) (hf : frob v = 1) : v.f = 1 := by
  apply Nat.eq_one_of_dvd_one
  by_contra bad
  let F := 𝓞 E ⧸ v.asIdeal
  let : Field F := Ideal.Quotient.field v.asIdeal
  have : CharP F v.resPrime.val := by
    apply (CharP.charP_iff_prime_eq_zero v.resPrime.property).mpr
    rw [← map_natCast (Ideal.Quotient.mk v.asIdeal),Ideal.Quotient.eq_zero_iff_mem,v.natCast_mem]
  have h : Nat.card F = v.resPrime.val ^ v.f := by
    rw [← v.absNorm_eq,Ideal.absNorm_apply,Submodule.cardQuot_apply]
  obtain ⟨x,hx⟩ := Erdos366.Sep.moved (p := v.resPrime) h bad
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hh : (frob v • b - b ^ v.resPrime.val) ∈ v.asIdeal := old_frob_at v b
  rw [hf,one_smul,← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_pow,sub_eq_zero] at hh
  rw [pow_one] at hx
  exact hx hh.symm

theorem split1876 (p : Nat.Primes)
    (h : coefficient {(1 : Gal(E/ℚ))} p.val ≠ 0) : Split E p.val := by
  rw [old_coefficient_class] at h
  have good : oldClassPrime (1 : Gal(E/ℚ)) p.val := by
    by_contra no
    exact h (ite_eq_right no)
  intro v hv
  refine ⟨good.2.1 v hv,residue1876 v ?_⟩
  have h' := (oldClassPrime_iff _ p good.2.1 ⟨v,hv⟩).mp good
  obtain ⟨g,hg⟩ := isConj_iff.mp ((oldClass_mem _ _).mp h')
  simpa using hg.symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.SplitAt1876
#print axioms Erdos366.Skeleton.Neutral.SplitIntervals1876
#print axioms Erdos366.Skeleton.Neutral.forget1876
#print axioms Erdos366.Skeleton.Neutral.residue1876
#print axioms Erdos366.Skeleton.Neutral.split1876
