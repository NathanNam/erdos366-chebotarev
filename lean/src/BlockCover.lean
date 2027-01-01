import BlockPlan

/-! Only simultaneous positive entries are tested. The common-frame
case needs no entry tests. We don't assert that actual cover points
have common frames or compatible active subspaces. -/
namespace Global366.SlotEnergy.Component.SymBlock
open Chain Matrix GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {K L : Type} [Field K] [NumberField K] [Fintype L] {n t : ℕ} {up : Bool}
    {x y : K} (D : Inputs x y (Positions n t up) (Residue n t up) L n)
    (sel : Mask n) (g₀ : Aut K)

def targetRows (τ : K →ₐ[ℚ] ℂ) (i j : Positions n t up) :=
  idealRows t up sel x y D.flag.c D.flag.d g₀ τ i j

theorem target_read (g : Aut K) (τ : K →ₐ[ℚ] ℂ) :
    normalizedRows D (targetRows D sel g₀) (Equiv.refl _) g τ =
      normalize x y D.flag.c D.flag.d g τ (idealRows t up sel x y D.flag.c D.flag.d g₀ τ) := by
  ext i j
  unfold normalize
  rw [Matrix.mul_diagonal]
  rfl

def Agrees : Prop :=
  ∀ (g : Aut K) (m : ℕ), m < D.mesh.N → ∀ (τ : K →ₐ[ℚ] ℂ) (i j : Positions n t up),
    0 < counts D.marked i g (D.mesh.z m) → 0 < finalOrders D.scalar n g (D.mesh.z m) j →
    normalize x y D.flag.c D.flag.d g τ (idealRows t up sel x y D.flag.c D.flag.d g₀ τ) i j =
      system ℂ n t up sel i j

theorem agrees_of_common
    (hf : ∀ g, frame n t up x y D.flag.c D.flag.d g = frame n t up x y D.flag.c D.flag.d g₀)
    (hp : ∀ g τ, price n t up x y g τ = price n t up x y g₀ τ) :
    Agrees D sel g₀ := by
  intro g _ _ τ i j _ _
  have he : idealRows t up sel x y D.flag.c D.flag.d g₀ τ =
      idealRows t up sel x y D.flag.c D.flag.d g τ := by
    unfold idealRows
    rw [hf g,hp g τ]
  rw [he,read_limit t up sel g D.flag.det]

theorem covers (fit : Fits sel (counts D.marked) D.scalar) (ha : Agrees D sel g₀) :
    Chain.Covers D (targetRows D sel g₀) := by
  refine ⟨positionOrder n t up,Equiv.refl _,?_⟩
  intro g m hm τ
  obtain ⟨q,hq,ho⟩ := fit g _ (D.left_pos m hm)
  obtain ⟨A,_⟩ := tied (RingHom.id ℂ) up sel q
  rw [hq,ho] at A
  refine ⟨system ℂ n t up sel,?_,⟨A⟩⟩
  intro i j hi hj
  rw [target_read]
  exact (ha g m hm τ i j hi hj).symm

end
end Global366.SlotEnergy.Component.SymBlock
open Global366.SlotEnergy.Component.SymBlock
#print axioms target_read
#print axioms agrees_of_common
#print axioms covers
