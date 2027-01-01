import SK300Anchor
import SK300Sim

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


open Gauss Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators
variable {F B ν X : Type} [Field F] [Field B]
  (Y : Gauss.Trial F ν X) (j₀ : ∀ s, Y.idx s) (hj : ∀ s x, Y.coeff s (j₀ s) x = 1)
  (U : Finset ν) (m : ℕ)

open Erdos366.Prices.Cut
open OAI.NumberTheory.Transcendence.Tensor
set_option maxHeartbeats 8500000

open OAI.NumberTheory.Transcendence
open scoped BigOperators

local notation "U₊" => U.image (some : ν → Option ν)

include hj in
/-- A single family of ordinary polynomials serves both evaluations.
It agrees at D=1, preserves complex magnitudes and transmits any cold
simulation of the uncleared family on the same layout. -/
theorem clearing300 [Finite X]
    (P : X → Y.gears.idx → MvPolynomial (Option ν ⊕ ↥U₊) F)
    (h₀ : ∀ x k, (∀ s, k s = j₀ s) → P x k = 0) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ W : X → Y.gears.idx → MvPolynomial (Option ν) F,
      (∀ x, atOne (W x) = (shield297 Y j₀ hj U m).gears.coeff x) ∧
      (∀ (σ : F →+* ℂ) (z : Option ν → ℂ), (∀ j ∈ U₊, ‖z j‖ = 1) →
        ∀ x k, ‖MvPolynomial.eval₂Hom σ z (W x k)‖ = ‖original300 Y U P σ z x k‖) ∧
      ∀ (B : Type) [Field B] (p : PriceAt B) (σ : F →+* B) (z : Option ν → B),
        (∀ j ∈ U₊, p.av (z j) = 1) →
        ∀ D : Body p.lab X,
          (⟨Y.gears.idx,Y.gears.lay,original300 Y U P σ z⟩ : Fam B X) ∈ D.lower →
          (deform197 (shield297 Y j₀ hj U m) W).mapCoeff
            (MvPolynomial.eval₂Hom σ z) ∈ D.lower := by
  obtain ⟨n,hn⟩ := joint300 Y j₀ hj U P h₀
  refine ⟨n,fun m hm => ?_⟩
  obtain ⟨W,hW,he⟩ := hn m hm
  refine ⟨W,hW,?_,?_⟩
  · intro σ z hz x k
    have hne (i) (hi : i ∈ U₊) : z i ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hz i hi];norm_num)
    rw [he ℂ σ z hne x k,factor300,norm_mul,norm_pow,norm_prod,prod_eq_one hz,one_pow,mul_one]
  · intro B _ p σ z hz D hD
    have hne (i) (hi : i ∈ U₊) : z i ≠ 0 := by
      intro h
      have hh := hz i hi
      rw [h,map_zero] at hh
      exact zero_ne_one hh
    refine lower300 Y p.lab (original300 Y U P σ z)
      (fun x k => MvPolynomial.eval₂Hom σ z (W x k)) (unitFactor300 Y j₀ U m z)
      ?_ (he B σ z hne) D hD
    intro s i
    change p.av _ ≤ _
    rw [unitFactor300]
    split
    · exact (map_one p.av).le
    rw [map_pow,map_prod,prod_eq_one hz,one_pow]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.clearing300
