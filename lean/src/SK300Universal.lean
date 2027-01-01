import SK297End
import SK299Multi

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

/-- One polynomial over F works simultaneously in every target field.
The field quantifier is inside the existence conclusion. -/
theorem clear300 (P : MvPolynomial (ν ⊕ ↥U) F) :
    ∃ (n : ℕ) (Q : MvPolynomial ν F), ∀ (B : Type) [Field B] (σ : F →+* B) (z : ν → B),
      (∀ i ∈ U, z i ≠ 0) →
      MvPolynomial.eval₂Hom σ z Q = (∏ i ∈ U, z i)^n *
        MvPolynomial.eval₂Hom σ (Sum.elim z (fun i : ↥U => (z i)⁻¹)) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0,MvPolynomial.C c,fun B _ σ z _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨a,A,hA⟩ := hp
    obtain ⟨b,B',hB⟩ := hq
    refine ⟨a+b,mask297 U b * A + mask297 U a * B',?_⟩
    intro B _ σ z hz
    rw [map_add,map_mul,map_mul,hA B σ z hz,hB B σ z hz,map_add,pow_add]
    simp only [mask297,map_pow,map_prod,MvPolynomial.eval₂Hom_X']
    ring
  | mul_X p i hp =>
    obtain ⟨a,A,hA⟩ := hp
    rcases i with i|i
    · refine ⟨a,A * MvPolynomial.X i,?_⟩
      intro B _ σ z hz
      rw [map_mul,hA B σ z hz,map_mul]
      simp [mul_assoc]
    · refine ⟨a+1,A * (∏ j ∈ U.erase i.val, MvPolynomial.X j),?_⟩
      intro B _ σ z hz
      rw [map_mul,hA B σ z hz,map_mul,map_prod,pow_succ]
      have hi := hz i.val i.property
      have he : (∏ j ∈ U.erase i.val, z j) = (∏ j ∈ U, z j) * (z i.val)⁻¹ := by
        rw [← div_eq_mul_inv,eq_div_iff hi]
        exact prod_erase_mul _ _ i.property
      simp only [MvPolynomial.eval₂Hom_X',Sum.elim_inr,he]
      ring

theorem family300 {I : Type} [Fintype I] (P : I → MvPolynomial (ν ⊕ ↥U) F) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ Q : I → MvPolynomial ν F,
      ∀ (i : I) (B : Type) [Field B] (σ : F →+* B) (z : ν → B), (∀ j ∈ U, z j ≠ 0) →
        MvPolynomial.eval₂Hom σ z (Q i) = (∏ j ∈ U, z j)^m *
          MvPolynomial.eval₂Hom σ (Sum.elim z (fun j : ↥U => (z j)⁻¹)) (P i) := by
  choose a A hA using fun i => clear300 U (P i)
  refine ⟨univ.sup a,?_⟩
  intro m hm
  refine ⟨fun i => mask297 U (m-a i) * A i,?_⟩
  intro i B _ σ z hz
  have hi : a i ≤ m := (le_sup (f:=a) (mem_univ i)).trans hm
  rw [map_mul,hA i B σ z hz,mask297,map_pow,map_prod,← mul_assoc]
  simp only [MvPolynomial.eval₂Hom_X',← pow_add,Nat.sub_add_cancel hi]


local notation "U₊" => U.image (some : ν → Option ν)

theorem multi300 [Finite X]
    (P : X → Y.gears.idx → MvPolynomial (Option ν ⊕ ↥U₊) F)
    (h₀ : ∀ x k, (∀ s, k s = j₀ s) → P x k = 0) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ Q : X → Y.gears.idx → MvPolynomial (Option ν) F,
      ∀ (x : X) (k : Y.gears.idx) (B : Type) [Field B] (σ : F →+* B) (z : Option ν → B),
        (∀ j ∈ U₊, z j ≠ 0) →
        MvPolynomial.eval₂Hom σ z (Q x k) = (∏ j ∈ U₊, z j)^(m*count299 Y j₀ k) *
          MvPolynomial.eval₂Hom σ (Sum.elim z (fun j : ↥U₊ => (z j)⁻¹)) (P x k) := by
  let := Fintype.ofFinite (X × Y.gears.idx)
  obtain ⟨n,hn⟩ := family300 U₊ (fun i : X × Y.gears.idx => P i.1 i.2)
  refine ⟨n,fun m hm => ?_⟩
  have h (x : X) (k : Y.gears.idx) :
      ∃ Q : MvPolynomial (Option ν) F, ∀ (B : Type) [Field B] (σ : F →+* B) (z : Option ν → B),
        (∀ j ∈ U₊, z j ≠ 0) →
        MvPolynomial.eval₂Hom σ z Q = (∏ j ∈ U₊, z j)^(m*count299 Y j₀ k) *
          MvPolynomial.eval₂Hom σ (Sum.elim z (fun j : ↥U₊ => (z j)⁻¹)) (P x k) := by
    by_cases hz : count299 Y j₀ k = 0
    · exact ⟨0,fun B _ σ z _ => by rw [h₀ x k (countZero299 Y j₀ k hz),map_zero,map_zero,mul_zero]⟩
    have he : n ≤ m * count299 Y j₀ k :=
      hm.trans (Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hz))
    obtain ⟨Q,hQ⟩ := hn _ he
    exact ⟨Q (x,k),hQ (x,k)⟩
  choose Q hQ using h
  exact ⟨Q,hQ⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.clear300
#print axioms Erdos366.Skeleton.Neutral.family300
#print axioms Erdos366.Skeleton.Neutral.multi300
