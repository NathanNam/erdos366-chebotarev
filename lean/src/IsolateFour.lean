import IsolatePacket

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census
open Volume Matrix
variable {I J : Type} [Fintype I] [Fintype J]

def signs (b : I → Bool) := Matrix.diagonal (fun i => if b i then (-1:ℂ) else 1)

theorem signs_built (b : I → Bool) : Built (signs b) := by
  apply Built.orthogonal
  ext i j
  rw [signs,Matrix.diagonal_mul,Matrix.conjTranspose_apply]
  by_cases he : i = j
  · subst j
    cases hi : b i <;> simp [hi]
  · simp [Matrix.diagonal_apply_ne _ (Ne.symm he),Matrix.one_apply_ne he]

/-- The three scalar diagonal blocks may have either sign. Only the last
three row groups can have arbitrary entries below their diagonal blocks. -/
def Four (A : Matrix I I ℂ) (Z : Matrix J J ℂ) : Prop :=
  ∃ (F G H : Type) (_ : Fintype F) (_ : Fintype G) (_ : Fintype H)
    (r t : (F ⊕ G ⊕ I ⊕ H) ≃ J)
    (b : G → Bool) (s : I → Bool) (h : H → Bool)
    (U : Matrix (G ⊕ I ⊕ H) F ℂ)
    (V : Matrix (I ⊕ H) G ℂ) (W : Matrix H I ℂ),
    Z = Matrix.reindex r t (Matrix.fromBlocks 1 0 U
      (Matrix.fromBlocks (signs b) 0 V
        (Matrix.fromBlocks (A * signs s) 0 W (signs h))))

theorem Four.built {A : Matrix I I ℂ} {Z : Matrix J J ℂ} (hf : Four A Z) (ha : Built A) :
    Built Z := by
  obtain ⟨F,G,H,f,g,i,r,t,b,s,h,U,V,W,rfl⟩ := hf
  exact ((Built.one.split ((signs_built b).split
    ((ha.product (signs_built s)).split (signs_built h) W) V) U).reorder r t)

end Census
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.signs_built
#print axioms Census.Four.built
