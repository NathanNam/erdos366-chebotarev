import SpliceFloor

/-! Mixing an equal-order summand on the left preserves every guide.
At a given level this summand is either wholly present or wholly absent. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {I S K : Type} [Field K] [Fintype I] [Fintype S] [DecidableEq S]

theorem mix_cut (q : I ⊕ S → ℕ) (hq : ∀ i j : I, q (.inl i) = q (.inl j))
    (B : Matrix I I K) (σ : K →+* ℂ) (hB : Built (B.map σ)) (k : ℕ) :
    Built ((cut (liftBasis S B) q k (Equiv.refl _)).map σ) := by
  by_cases h : ∀ i, k ≤ q (.inl i)
  · let e : Active q k ≃ I ⊕ {s : S // k ≤ q (.inr s)} :=
      { toFun := fun
          | ⟨.inl i, _⟩ => .inl i
          | ⟨.inr s, hs⟩ => .inr ⟨s, hs⟩
        invFun := Sum.elim (fun i => ⟨.inl i, h i⟩) (fun s => ⟨.inr s.val, s.property⟩)
        left_inv := by rintro ⟨i|s, _⟩ <;> rfl
        right_inv := by rintro (i|⟨s,_⟩) <;> rfl }
    have hb := (Built.split hB (Built.one (I := {s : S // k ≤ q (.inr s)})) 0).reorder e.symm e.symm
    convert hb using 1
    ext a b
    rcases a with ⟨i|i,hi⟩ <;> rcases b with ⟨j|j,hj⟩ <;>
      simp [cut,liftBasis,e,Matrix.one_apply,Subtype.ext_iff,apply_ite σ]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hn (j : I) : ¬ k ≤ q (.inl j) := by rwa [← hq i j]
    have he : ((cut (liftBasis S B) q k (Equiv.refl _)).map σ) = 1 := by
      ext a b
      rcases a with ⟨i|i,ha⟩
      · exact (hn i ha).elim
      rcases b with ⟨j|j,hb⟩
      · exact (hn j hb).elim
      simp [cut,liftBasis,Matrix.one_apply,Subtype.ext_iff,apply_ite σ]
    rw [he]
    apply Built.orthogonal
    simp
    exact Guide.one_swap _ _

variable [DecidableEq I]

def basisGuide (q : I ⊕ S → ℕ) (hq : ∀ i j : I, q (.inl i) = q (.inl j))
    (B R : Matrix I I K) (hR : R * B = 1) (σ : K →+* ℂ) (hb : Built (R.map σ)) :
    Guide (liftBasis S B) q q (fun _ => 0) σ where
  e := Equiv.refl _
  C := liftBasis S R
  orders _ := rfl
  support := by
    rintro (i|i) (j|j) h
    · exact ((hq j i).not_lt h).elim
    · rfl
    · rfl
    · simp [liftBasis,ne_of_apply_ne (fun s => q (.inr s)) h.ne.symm]
  built := mix_cut q hq R σ hb
  lead i j _ := by
    have he : liftBasis S R * liftBasis S B = 1 := by
      simp [liftBasis,Matrix.fromBlocks_multiply,hR]
    rw [he,Matrix.one_apply]
    by_cases h : i = j <;> simp [h]

def left_mix {M : Matrix (I ⊕ S) (I ⊕ S) K} {q o p : I ⊕ S → ℕ} {σ : K →+* ℂ}
    (D : Guide M q o p σ) (hq : ∀ i j : I, q (.inl i) = q (.inl j))
    (B R : Matrix I I K) (hR : R * B = 1) (hb : Built (R.map σ)) :
    Guide (liftBasis S B * M) q o p σ :=
  (basisGuide q hq B R hR σ hb).act D
    (fun _ _ _ => le_rfl) (fun _ _ h => (h rfl).elim) (fun _ _ h => (h rfl).elim)

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms mix_cut
#print axioms basisGuide
#print axioms left_mix
