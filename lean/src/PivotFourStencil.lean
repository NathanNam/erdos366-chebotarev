import IsolateShape

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
open GainLink.Packet GainLink NumberField Finset Interlace Station Chain LiftChain Matrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
variable {I J F G H : Type} {n k v : ℕ}

variable [Fintype I]

/-- Specify the three additional groups as part of the assertion. -/
def FourOn (F G H : Type) (A : Matrix I I ℂ) (Z : Matrix J J ℂ) : Prop :=
  ∃ (r t : (F ⊕ G ⊕ I ⊕ H) ≃ J)
    (b : G → Bool) (s : I → Bool) (h : H → Bool)
    (U : Matrix (G ⊕ I ⊕ H) F ℂ)
    (V : Matrix (I ⊕ H) G ℂ) (W : Matrix H I ℂ),
    Z = Matrix.reindex r t (Matrix.fromBlocks 1 0 U
      (Matrix.fromBlocks (signs b) 0 V
        (Matrix.fromBlocks (A * signs s) 0 W (signs h))))

theorem FourOn.four [Fintype F] [Fintype G] [Fintype H] {A : Matrix I I ℂ} {Z : Matrix J J ℂ}
    (h : FourOn F G H A Z) : Four A Z :=
  ⟨F,G,H,inferInstance,inferInstance,inferInstance,h⟩

/-- Only the diagonal and strictly upper blocks impose conditions. -/
theorem four_of_entries {A : Matrix I I ℂ} {Z : Matrix J J ℂ}
    (r t : (F ⊕ G ⊕ I ⊕ H) ≃ J)
    (b : G → Bool) (s : I → Bool) (h : H → Bool)
    (hF : ∀ i j, Z (r (.inl i)) (t j) = if j = .inl i then 1 else 0)
    (hG : ∀ i j, Z (r (.inr (.inl i))) (t (.inr j)) =
        if j = .inl i then (if b i then -1 else 1) else 0)
    (hI : ∀ i j, Z (r (.inr (.inr (.inl i)))) (t (.inr (.inr (.inl j)))) =
        A i j * (if s j then -1 else 1))
    (hIH : ∀ i j, Z (r (.inr (.inr (.inl i)))) (t (.inr (.inr (.inr j)))) = 0)
    (hH : ∀ i j, Z (r (.inr (.inr (.inr i)))) (t (.inr (.inr (.inr j)))) =
        if i = j then (if h i then -1 else 1) else 0) :
    FourOn F G H A Z := by
  let U : Matrix (G ⊕ I ⊕ H) F ℂ := Matrix.of fun i j => Z (r (.inr i)) (t (.inl j))
  let V : Matrix (I ⊕ H) G ℂ := Matrix.of fun i j => Z (r (.inr (.inr i))) (t (.inr (.inl j)))
  let W : Matrix H I ℂ := Matrix.of fun i j =>
    Z (r (.inr (.inr (.inr i)))) (t (.inr (.inr (.inl j))))
  refine ⟨r,t,b,s,h,U,V,W,?_⟩
  ext x y
  obtain ⟨i,rfl⟩ := r.surjective x
  obtain ⟨j,rfl⟩ := t.surjective y
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rcases i with i|i|i|i <;> rcases j with j|j|j|j <;>
    simp [U,V,W,hF,hG,hI,hIH,hH,signs,Matrix.one_apply,Matrix.diagonal_apply] <;> (by_cases hh : i = j <;> simp [hh,Ne.symm])

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
#print axioms four_of_entries
#print axioms FourOn.four
