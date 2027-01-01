import SK300Universal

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

local notation "U₊" => U.image (some : ν → Option ν)

theorem renameEval300 (σ : F →+* B) (z : Option ν → B) (P : MvPolynomial ν F) :
    MvPolynomial.eval₂Hom σ z (MvPolynomial.rename some P) =
      MvPolynomial.eval₂Hom σ (z ∘ some) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add A B hA hB => rw [map_add,map_add,map_add,hA,hB]
  | mul_X A i hA => rw [map_mul,map_mul,map_mul,hA]; simp


def original300
    (P : X → Y.gears.idx → MvPolynomial (Option ν ⊕ ↥U₊) F)
    (σ : F →+* B) (z : Option ν → B) (x : X) (k : Y.gears.idx) :=
  MvPolynomial.eval₂Hom σ (z ∘ some) (Y.gears.coeff x k) +
    (1 - z none) *
    MvPolynomial.eval₂Hom σ (Sum.elim z (fun j : ↥U₊ => (z j)⁻¹)) (P x k)

def unitFactor300 (z : Option ν → B) (s : Y.S) (j : Y.idx s) : B :=
  if j = j₀ s then 1 else (∏ i ∈ U₊, z i)^m

theorem factor300 (z : Option ν → B) (k : Y.gears.idx) :
    (∏ s, unitFactor300 Y j₀ U m z s (k s)) =
      (∏ i ∈ U₊, z i)^(m * count299 Y j₀ k) := by
  rw [pow_mul,count299,← Finset.prod_pow_eq_pow_sum]
  refine prod_congr rfl fun s _ => ?_
  rw [unitFactor300]
  split <;> simp [*]

include hj in
theorem joint300 [Finite X]
    (P : X → Y.gears.idx → MvPolynomial (Option ν ⊕ ↥U₊) F)
    (h₀ : ∀ x k, (∀ s, k s = j₀ s) → P x k = 0) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ W : X → Y.gears.idx → MvPolynomial (Option ν) F,
      (∀ x, atOne (W x) = (shield297 Y j₀ hj U m).gears.coeff x) ∧
      ∀ (B : Type) [Field B] (σ : F →+* B) (z : Option ν → B), (∀ i ∈ U₊, z i ≠ 0) →
      ∀ (x : X) (k : Y.gears.idx),
        MvPolynomial.eval₂Hom σ z (W x k) = original300 Y U P σ z x k *
          ∏ s, unitFactor300 Y j₀ U m z s (k s) := by
  obtain ⟨n,hn⟩ := multi300 Y j₀ U P h₀
  refine ⟨n,fun m hm => ?_⟩
  obtain ⟨Q,hQ⟩ := hn _ hm
  refine ⟨reserve299 Y j₀ hj U m Q,anchor299 Y j₀ hj U m Q,?_⟩
  intro B _ σ z hz x k
  have hs : (∏ i ∈ U₊, z i) = ∏ i ∈ U, z (some i) :=
    prod_image (fun _ _ _ _ h => Option.some.inj h)
  rw [reserve299,map_add,renameEval300,gears299,map_mul,map_mul,hQ x k B σ z hz,
    map_sub,map_one,MvPolynomial.eval₂Hom_X',mask297,map_pow,map_prod,original300,factor300]
  simp only [MvPolynomial.eval₂Hom_X',Function.comp_apply]
  rw [← hs,mul_left_comm (1-z none),← mul_add,mul_comm]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.renameEval300
#print axioms Erdos366.Skeleton.Neutral.original300
#print axioms Erdos366.Skeleton.Neutral.unitFactor300
#print axioms Erdos366.Skeleton.Neutral.factor300
#print axioms Erdos366.Skeleton.Neutral.joint300
