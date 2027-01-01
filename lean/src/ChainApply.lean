import ChainIdeal
import ChainResult
import ChainCompAux

/-! A sufficient route to the earlier determinant bound. A completed
normalized matrix may use the scalar schedule theorem, or any other
construction giving the same active-row certificate. -/
namespace Global366.SlotEnergy.Component.Chain
open GainLink.Packet Matrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {I : Type} [Fintype I] [LinearOrder I]

def Realized (Y : Matrix I I ℂ) (q o : I → ℕ) :=
  ∃ M : Matrix I I ℂ, (∀ i j, 0 < q i → 0 < o j → M i j = Y i j) ∧
    Nonempty (Cert M q o (RingHom.id ℂ))

theorem realized_schedule (Y : Matrix I I ℂ) (q o : I → ℕ) (zs : List (Act I))
    (hv : Valid [] zs) (ho : orders q zs = o)
    (hm : ∀ i j, 0 < q i → 0 < o j → full ℂ zs i j = Y i j) :
    Realized Y q o := by
  subst o
  obtain ⟨D,_⟩ := certificate (RingHom.id ℂ) q zs hv
  exact ⟨_,hm,⟨D⟩⟩

theorem realized_branch (t : ℕ) (up : Bool) (q : Lines t → ℕ) :
    Realized (full ℂ (branch t up)) q (orders q (branch t up)) :=
  realized_schedule _ _ _ _ (branch_valid t up) rfl (fun _ _ _ _ => rfl)

variable {K S P L : Type} [Field K] [NumberField K] [Fintype S] [Fintype P] [Fintype L]
    {n : ℕ} {x y : K}

def Covers (D : Inputs x y P S L n) (X : (K →ₐ[ℚ] ℂ) → P → Coord n S → ℂ) :=
  ∃ (_ : LinearOrder (Coord n S)) (e : Coord n S ≃ P),
    ∀ (g : Aut K) (m : ℕ), m < D.mesh.N → ∀ τ : K →ₐ[ℚ] ℂ,
      Realized (normalizedRows D X e g τ) (packetOrders D e g (D.mesh.z m))
        (finalOrders D.scalar n g (D.mesh.z m))

theorem covers_ideal {D : Inputs x y P S L n} {X : (K →ₐ[ℚ] ℂ) → P → Coord n S → ℂ}
    (h : Covers D X) : D.Ideal X := by
  obtain ⟨ord,e,hs⟩ := h
  exact ideal_of_completions D X e hs

end
end Global366.SlotEnergy.Component.Chain
open Global366.SlotEnergy.Component.Chain
#print axioms realized_schedule
#print axioms realized_branch
#print axioms covers_ideal
