import SK673End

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


open Matrix MvPolynomial Erdos366.Chain Erdos366.Edge
variable {I D R L : Type} [CommRing R] [CommRing L]
    (A : Subring L) (f : R →+* L) (z : I → L) (t : L)
set_option maxHeartbeats 3400000

theorem gated686 (hf : ∀ a, f a ∈ A) (hz : ∀ i, z i ∈ A) (ht : ∀ i, t * z i ∈ A)
    (p : MvPolynomial I R) (hp : constantCoeff p = 0) : t * eval₂ f z p ∈ A := by
  suffices h : eval₂ f z p ∈ A ∧ t * (eval₂ f z p - f (constantCoeff p)) ∈ A by
    simpa only [hp,map_zero,sub_zero] using h.2
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a => simp [hf]
  | add p q h k =>
    rw [eval₂_add,map_add,map_add,add_sub_add_comm,mul_add]
    exact ⟨A.add_mem h.1 k.1,A.add_mem h.2 k.2⟩
  | mul_X p i h =>
    rw [eval₂_mul,eval₂_X,map_mul,constantCoeff_X,mul_zero,map_zero,sub_zero,mul_left_comm]
    exact ⟨A.mul_mem h.1 (hz i),A.mul_mem h.1 (ht i)⟩

variable [Fintype D] [DecidableEq D]

theorem legal686 (b : Link I D) (bs : List (Link I D))
    (B : Triple D (MvPolynomial I R)) (h : Legal b bs B) (k i : D) :
    constantCoeff (B.A k i) = 0 ∧ constantCoeff (B.P k i) = 0 ∧
      constantCoeff (B.Q k i) = 0 := by
  have h0 (j : I) : ¬ (Finsupp.single j 1 : I →₀ ℕ) ≤ 0 := by
    intro hu
    have h := hu j
    simp at h
  have loc (p : MvPolynomial I R) (hp : Fits (Local b.e b.l k) p) :
      constantCoeff p = 0 := by
    rw [constantCoeff_eq]
    by_contra hn
    obtain ⟨r,_,hr⟩ := hp 0 (mem_support_iff.mpr hn)
    exact h0 _ hr
  obtain ⟨⟨ha,_⟩,⟨hp,_⟩,hq,_⟩ := h k i
  refine ⟨?_,loc _ hp,loc _ hq⟩
  rw [constantCoeff_eq]
  by_contra hn
  rcases ha 0 (mem_support_iff.mpr hn) with ⟨r,_,_,_,hr⟩ | ⟨r,s,_,_,hrs⟩
  · exact h0 _ hr.ge
  · exact h0 (b.e r) (le_trans (self_le_add_right _ _) hrs)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gated686
#print axioms Erdos366.Skeleton.Neutral.legal686
