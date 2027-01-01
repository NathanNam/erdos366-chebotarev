import SK232End
import SK212End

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


open Global366.GainLink.Packet
variable {C D Y : Type} [Fintype C] [Fintype D] [Fintype Y]
  (e : C ⊕ D ≃ Y) (r : Fin (Fintype.card C) ⊕ D ≃ Fin (Fintype.card Y))
  (M : Matrix (Fin (Fintype.card C)) C (𝓞 E))

omit [IsGalois ℚ E] [NumberField E] in
theorem bijective242 (hm : Function.Bijective M.mulVec) :
    Function.Bijective ((pad232 e M).submatrix r.symm id).mulVec := by
  have eq (x : Y → 𝓞 E) : ((pad232 e M).submatrix r.symm id).mulVec x =
      (pad232 e M).mulVec x ∘ r.symm := rfl
  obtain ⟨hi,hs⟩ := padBijective232 e M hm
  constructor
  · intro x y h
    apply hi
    rw [eq,eq] at h
    funext a
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun h (r a)
  intro u
  obtain ⟨x,hx⟩ := hs (u ∘ r)
  exact ⟨x, by rw [eq,hx]; funext i; simp⟩

omit [IsGalois ℚ E] [Fintype D] in
theorem entries242 {H : ℝ} (h : 1 ≤ H) (hb : boundedEntries M H) :
    boundedEntries ((pad232 e M).submatrix r.symm id) H := by
  intro i j φ
  obtain ⟨c,rfl⟩ := e.surjective j
  simp only [Matrix.submatrix_apply,id_eq]
  have h0 : 0 ≤ H := zero_le_one.trans h
  rcases r.symm i with a | b
  · rw [padLeft232]
    cases c with
    | inl t => exact hb a t φ
    | inr t => simpa using h0
  rw [padRight232]
  cases c with
  | inl t => simpa using h0
  | inr t =>
    simp only [Sum.elim_inr,Matrix.one_apply]
    split
    · simpa using h
    simpa using h0

omit [IsGalois ℚ E] in
theorem actual242 (p : Plan d G) (j : Y → Alphabet d)
    (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)
    (hm : Function.Bijective M.mulVec) (h : Fin (Fintype.card C) → ℝ)
    (hh : ∀ i, 0 ≤ h i) :
    let N := (pad232 e M).submatrix r.symm id
    let k := Sum.elim h (fun _ : D => (0:ℝ)) ∘ r.symm
    increment (restrictTo d p j) sys pr l N k =
      increment (restrictTo d p (j ∘ fun c => e (.inl c))) sys pr l M h := by
  intro N k
  have he : extension (restrictTo d p j) N k =
      extension (restrictTo d p j) (pad232 e M) (Sum.elim h (fun _ => 0)) := by
    unfold extension
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← r.sum_comp]
    have eq (i) : N (r i) = pad232 e M i := by
      funext u
      simp [N]
    simp only [k,Function.comp_apply,Equiv.symm_apply_apply,eq]
    
  rw [← retained232 d p j e sys pr l M hm h hh]
  unfold increment
  rw [he]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bijective242
#print axioms Erdos366.Skeleton.Neutral.entries242
#print axioms Erdos366.Skeleton.Neutral.actual242
