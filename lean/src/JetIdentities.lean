import JetVolume
/-! Finite-frequency change of coefficients and symmetric powers with
the four volumes defined through cyclic quotient filtrations. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes} {F : Fontaine p} {S ι : Type} [CommRing S] {m e : ℕ}
open Change
open NumberField Polynomial

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {σ : Fin e ≃ Fontaine.Branch p K}
variable {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]} {d : ℕ} {q : ℚ} {U : F.A}
variable (R : Constants K σ s Q) (X : Model F s Q d) (hU : RationalShift F q U)

def FourVolumes (n : ℕ) (u : ℝ) : Prop :=
  ∃ l h l' h' : ℝ,
    (baseTable (modelRows X hU 1)).HasVolume (baseOrders p u) l ∧
    (baseTable (modelRows X hU n)).HasVolume (profile p u n) h ∧
    (branchTable (R.extRows X hU 1)).HasVolume (fun j => baseOrders p u j.1) l' ∧
    (branchTable (R.extRows X hU n)).HasVolume (fun j => profile p u n j.1) h' ∧
    l = X.baseCost U u ∧ h = X.total U n u ∧
    l' = (e:ℝ)*l + ord p (discr K : ℂ_[p])/2 * mass p (low p u) ∧
    h' = (e:ℝ)*h + ord p (discr K : ℂ_[p])/2 * squares p u n ∧
    h' = Orders.J n * (l' - branchContact F K σ (low p u)/2) +
      (n+1:ℝ) * branchContact F K σ (high p u n)

theorem as_lengths {n : ℕ} {u : ℝ} {L : List (Fin 8 × Fin (1+1))}
    {M : List (Fin 8 × Fin (n+1))} (hc : Compared R X hU n u L M) :
    FourVolumes R X hU n u := by
  have h₁ := fun j => (table_count j L instBEqOfDecidableEq instBEqProd).trans (hc.lowCount j)
  have h₂ := fun j => (table_count j M instBEqOfDecidableEq instBEqProd).trans (hc.highCount j)
  refine ⟨_,_,_,_,base_volume _ (model_independent X hU 1) _ L h₁,
    base_volume _ (model_independent X hU n) _ M h₂,
    branch_volume _ _ L h₁ hc.lowAttain, branch_volume _ _ M h₂ hc.highAttain,
    hc.base,hc.power,?_,?_,hc.symmetric⟩
  · rw [hc.base,hc.changeBase]
  · rw [hc.power,hc.changePower]

theorem fixed_quotients (F : Fontaine p) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (σ : Fin e ≃ Fontaine.Branch p K)
    (s : Fin 8 → ℂ_[p]) (hs : DefinedOver K s) (Q : Fin 8 → Quad ℚ[X])
    (hdet : ∀ i, aeval (s i) (Q i).det = 1) (q : ℚ) (hq : 0 ≤ q) :
    Nonempty (Constants K σ s Q) ∧
    ∃ (U : F.A) (hU : RationalShift F q U) (X : ∀ d, Model F s Q d),
      ∀ (n : ℕ), Even n → ∀ u : ℝ, 1 ≤ u →
        ∀ R : Constants K σ s Q, FourVolumes R (X (max 2 (3*n))) hU n u := by
  obtain ⟨hR,U,hU,X,hX⟩ := fixed_w9_w10 F K σ s hs Q hdet q hq
  refine ⟨hR,U,hU,X,?_⟩
  intro n hn u hu R
  obtain ⟨_,_,h⟩ := hX n hn u hu
  exact as_lengths R _ hU (h R)

#print axioms as_lengths
#check fixed_quotients
#print axioms fixed_quotients
end
end Global366.Jet
